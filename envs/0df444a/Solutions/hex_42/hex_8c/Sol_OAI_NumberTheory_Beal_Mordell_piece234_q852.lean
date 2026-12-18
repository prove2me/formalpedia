-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece234_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:32:47.162834+00:00
-- url     : https://prove2.me/submissions/c286d9fb-b84a-47d8-8356-6c77a0729341

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.GrindInstances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_0a.hex_3d.Def_OAIQ852BL006
import Definitions.hex_6b.hex_8b.Def_OAIQ852BL009
import Theorems.hex_f1.hex_aa.Thm_OAI_NumberTheory_Beal_Mordell_Check_fast_eq_q852
import Theorems.hex_5d.hex_75.Thm_OAI_NumberTheory_Beal_Mordell_Check_sound_q852

section
-- module Solutions.OAIQ852BL.Beal_Mordell_Certificate
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Certificate

Kernel-checked proof of the finite exclusion. Each large integer literal
below is a tape of witness data for a piece of the search. We rely on Lean
kernel reduction on naturals. Each piece certifies that the optimized
checker returned exactly 1 (success) on its interval and tape: this proof
of equality is just reflexivity.

The Python in the comment is for reproducibility of the data; **not**
used by Lean and **not** needed to trust the proof.

### How the data was found (explanation only)

The checker proofs don't depend on any of this. To find a witness for a
form, exponent, and line information (if applicable), the idea is:

* Look for a projective root of the cubic mod T (respecting the line
  mod 3 when supplied). Use Newton lifting. For a simple starting value,
  use coordinates adapted to the Hessian, which should have rank one
  mod |z|: take a basis v,w with H(v) a unit and w in the kernel.
  One can then expect F(v+xw) to look quite linear mod |z|. If 3 divides
  z, divide out a 3 and use the line for any ambiguity.
* Take the lattice of vectors aligned with the root mod T (mod T/3 if
  divisible by 3). We choose a short vector in the lattice in a suitable
  metric via binary lattice reduction, and take the primitive part.
  This is to trade off good archimedean behavior against large gcd of
  F with T (still giving a good lower bound on the determinant).
* For a radial witness, use the same positive metric as in Reduction.
  For angular witnesses targeting L < H(t) ≤ U, seek vectors near each
  real projective root r. Heuristic: write x = h(r,p), y = det(p,r).
  By the bracket and syzygy,

      H(p) = (x² − z y²) / H(r),
      F(p)² = y² (3 x² + z y²)² / H(r)³.

  Near r, dividing the left side of the angular test inequality by
  2 H(p)² gives approximately

      (T² x² + 9 U L² y²) / H(r).

  Thus a natural metric for the shortest-vector call. Limit the band
  width by trial and error, to have the checks pass.
-/

/-
Python 3.10+. Prints the section between BEGIN/END markers below.

from math import gcd, isqrt

TOP = 93750000000
DIRS = ((1,0), (0,1), (1,1), (1,-1))
BIAS = 2**19

def add(p, n, q):
    return p[0] + n*q[0], p[1] + n*q[1]

def det(p, q):
    return p[0]*q[1] - p[1]*q[0]

def dehom(p):
    x, y = p
    n = gcd(x, y) * (-1 if x < 0 else 1)
    return x//n, y//n

def gauss(p, q, dot):
    # Shorten q by p; repeat until reduced.
    a, b, c = dot(p,p), dot(p,q), dot(q,q)
    for _ in range(1000):
        if a > c:
            a, c, p, q = c, a, q, p
        if 2*abs(b) <= a:
            return p, q
        k = (2*b + a) // (2*a)
        q = add(q, -k, p)
        c += k*(k*a - 2*b)
        b -= k*a
    raise ValueError("reduction")

def lattice(Z, F, dot, T, line):
    # Find F(v + Xw) = 0 mod T. Adapt the basis to make this easy.
    v = next((1,y) for y in range(Z) if gcd(Z, dot((1,y), (1,y))) == 1)
    k = dot(v,(0,1))*pow(dot(v,v), -1, Z) % Z
    w = add((0,1), -k, v)
    g = gcd(Z,3)
    # Interpolate F(v + Xw)/g. Then linear start and Newton lift.
    a, d = F(v)//g, F(w)//g
    plus, minus = F(add(v,1,w))//g, F(add(v,-1,w))//g
    b, c = (plus-minus)//2 - d, (plus+minus)//2 - a
    s = Z//g
    x = -a*pow(b, -1, s) % s
    if line and s % 3:
        x = next(t for t in range(x,3*s,s) if det(add(v,t,w), line) % 3 == 0)
        s *= 3
    while s < T//g:
        # All prime factors now present.
        s = gcd(s*s, T//g)
        deriv = b + x*(2*c + x*3*d)
        x = (x - (a+x*(b+x*(c+x*d)))*pow(deriv, -1, s)) % s
    return add(v,x,w), add((0,0),s,w)

def roots(a,b,c,d,z):
    # Integer approximations to real roots used to aim witnesses.
    D = 2**180
    if a == 0:
        yield (1,0)
        if z < 0:
            v = isqrt((9*c*c - 12*b*d)*D*D)
            yield (-3*c*D-v, 6*b*D)
            yield (-3*c*D+v, 6*b*D)
        return
    extrema = []
    if z < 0:
        v = isqrt((b*b - a*c)*D*D)
        extrema = [(-b*D-v)//a, (-b*D+v)//a]
    stop = (2 + 3*b + 3*abs(c) + abs(d))*D
    b,c,d = 3*b*D, 3*c*D**2, d*D**3
    up = True
    for lo,hi in zip([-stop]+extrema, extrema+[stop]):
        while hi-lo > 1:
            x = (lo+hi)//2
            if (d+x*(c+x*(b+x*a)) >= 0) == up:
                hi = x
            else:
                lo = x
        yield (hi,D)
        up = not up

def solve(tape, z, roots, F, dot, m, T, line):
    Z, weight = abs(z), z + abs(z)

    def metric(r,s,t):
        return lambda p,q: s*dot(p,r)*dot(q,r) + t*det(p,r)*det(q,r)

    radial_metric = dot if z < 0 else metric(roots[0], 1, z)
    p,q = gauss(*lattice(Z, F, dot, T, line), radial_metric)

    def stats(v):
        f,h = F(v), dot(v,v)
        k = 1 if line and det(v,line) % 3 == 0 else 3
        n = gcd(T,f)
        return f,h, n//gcd(n, 3*(k*h)**m), h**3 + weight*f*f

    def emit(b, vectors):
        tape.append((7,b))
        for x,y in vectors:
            n = max(x.bit_length()-1, y.bit_length())
            tape.extend([(6,n), (n+1,x), (n+1,y + 2**n)])

    def band(L,U):
        vs = []
        for r in roots:
            t,_ = gauss(p,q, metric(r, T*T, 9*U*L*L))
            v = dehom(t)
            f,h,M,S = stats(v)
            if 2*(L*L*U*f*f + T*T*S) >= (M*L*h)**2:
                return
            vs.append(v)
        if z < 0:
            r,s,t = vs
            if dot(r,s)*dot(s,t)*dot(t,r) > 0:
                return
        return vs

    v = dehom(p)
    f,h,M,S = stats(v)
    b = next(i for i in range(64,-1,-1)
             if S*(2**(3*i) + weight*T*T) < (Z*M*M)**3)
    emit(b, [v])
    while b < 64:
        for i in range(64,b,-1):
            vs = band(2**b, 2**i)
            if vs:
                emit(i, vs)
                b = i
                break
        else:
            raise ValueError("band")

def leaf(a,b,c,d,tape):
    # Mirrors 'form', 'sieve'. If no tape, just for chunk cost.
    if (b*c-a*d) % 2:
        return 2
    A,B,C = b*b-a*c, (b*c-a*d)//2, c*c-b*d
    z = B*B-A*C
    Z = abs(z)
    cost = 4
    if Z<2 or 3*A*A > 4*Z or 27*a**4 > 256*Z or gcd(A,B,C) != 1:
        return cost

    def F(p):
        x,y = p
        return a*x**3 + 3*x*y*(b*x+c*y) + d*y**3

    def dot(p,q):
        (x,y),(u,v) = p,q
        return A*x*u + B*(x*v+y*u) + C*y*v

    aims = None
    for m in range(5,84):
        T = Z**m
        if T*T*Z > 2**167:
            break
        cost += 5
        if Z % 3:
            lines = [None] if any(F(v)%9 in (T%9, -T%9) for v in DIRS) else []
        else:
            lines = [v for v in DIRS if F(v)%9 == 0 and dot(v,v)%3]
        for r in lines:
            cost += 9 if T.bit_length() > 60 else 25
            if tape is not None:
                if aims is None:
                    aims = list(roots(a,b,c,d,z))
                solve(tape, z, aims, F, dot, m, T, r)
    return cost

def digit_info(pref):
    if not pref:
        return 3750000000, 25, lambda a: a
    if len(pref)==1:
        a, = pref
        return 150000000, (a or 14), lambda b: b-(a==0)
    if len(pref)==2:
        a,b = pref
        return 300000, (445 if a else 2*b), lambda c: 222-(b*b-a*c) if a else c
    a,b,c = pref
    bound = 37169 if a else min(37169, 204*b*b)
    A = b*b-a*c

    def digit(d):
        t = b*c-a*d
        if 2*b*A-a*t < 0:
            return -1
        return max(-1, 4*bound + t*t - 4*A*(c*c-b*d))

    return 1, 8*bound+1, digit

def scan(left, right, tape, pref=(), key=0):
    # Mirrors 'search'. Emit tape and yield cost events.
    if len(pref)==4:
        yield key, leaf(*pref,tape)
        return
    w,n,digit = digit_info(pref)

    def lower(k):
        x,y = -BIAS, BIAS-1
        while y-x > 1:
            m = (x+y)//2
            if digit(m) < k:
                x = m
            else:
                y = m
        return y

    yield key, 8
    i = lower(min(n, max(0,(left-key)//w)))-1
    j = lower(min(n, (right-key+w-1)//w))
    if tape is not None:
        tape.extend([(20,i+BIAS), (20,j+BIAS)])
    for x in range(i+1,j):
        yield from scan(left, right, tape, pref+(x,), key+w*digit(x))

def chunks():
    left = cost = 0
    for key,c in scan(0, TOP, None):
        if cost+c > 3000 and key > left:
            yield left,key
            left,cost = key,0
        cost += c
    yield left,TOP

def join(i,j,depth=0):
    if i+1 == j:
        return f"piece{i}"
    m = (i+j)//2
    sep = ("\n" + "  "*(depth+2)) if j-i > 4 else " "
    return "(Chunk.join" + sep + join(i,m,depth+1) + sep + join(m,j,depth+1) + ")"

def generate():
    for i,(left,right) in enumerate(chunks()):
        tape = []
        for _ in scan(left, right, tape):
            pass
        n = 1
        for b,x in reversed(tape):
            n = n*2**b + x
        print(f"private theorem piece{i} : Chunk {left} {right} :=\n"
              f"  certify {hex(n)} (by inline_nat_rfl)\n")
    print("public theorem exclusion : Exclusion :=")
    print("  Chunk.all\n  " + join(0,i+1))

generate()

-/

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Mordell

private theorem certify {l r : ℕ} (tape : ℕ) (h : Check.fast l r tape = 1) :
    Chunk l r := by
  rw [Check.fast_eq_q852] at h
  exact Check.sound_q852 ⟨tape, h.symm ▸ Nat.one_ne_zero⟩

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
private theorem piece234_q852_oai : Chunk 7563183048 7563775232 :=
  certify 0x1e15451393506e4497e02de3e859de31b8d2b9d240a46b712b325bf1e1e819fb89c4d795bc5fe5f4901939a5bf1d30038f7a8a045f9c9cf4c9b6633b0326ec75d7fc14611721808a7a01f8093c0a3538b5555c09f4583ae668ca09c7f67548bbdc14d5cf130c085d3332a1b94f752a3f09e043a1174705280583b02c502c76dbb05857e0e92073585506b0e519c73f0216177f6f3aea71a9d492061b80a23ab72a93f3f0229861e836f30e667b238073173c996ff9d94bf492510286ea3f57b0b176d9b17384fd0f9c9799c5010f7fb4e15fba45cc14a83cb2048c6804f7e4be02bafb09ce289e11f7bfcc8992059bf0726e360e31ef4055636e47b90669c4588e0526e8e6c4d26dbaea79562b14e671f889202bb4efac38e61ceb6a825d16407566fb5c9152ee1c7ca960efb1af904e88d8cc5103bce565c8c5a1773b75e60ed5e3b8271bbccd0280c2d180c5e343e9e8a02b2379b24244445ebaadcf0304f887c5d58f85b7081f438ac5e71e536c372c0a5631fa097216630ec1b9318b66c83a4100b902c0b5281fef1d81b5e139677f8c38dc4b993ff8007b8bf71c67bf69931a120ca37fa4de575d9240aa445cc1a9051865df28d5913e626399691fdb16d736dd133f2642aa7fdf97e0db78d0645003274a78b449638195ab1bba5c59a86f240c77875ec8f875233c806578aee54824ca8912806b91a2ac6ae4a85cc014d1a81ba6ff425fb60684dc5db6cdd664ef3ebb921b4882319e44774cf6ae2a452c50ecfa25537216a5499ec80e588c8ea1bbe5811a21fda2f443bb4df4b14c7d3c3d62c88e1d173737f933a34a5368d4bf62ec21c1d73ddf8194146dab469a83f5027e7ed275cc64f029e0551f14439fbf74e1f5140d3e6d68617a55c0212ba6c8d0641c2951dca5d71152ad2d85a6b9b33509170e9204baad7d87ba3c4d3adea6d443dfb6b15844697627e08c5a48845576290c13c7ab0fa2d76c87a380dcaa0f11a38cbb2fd14c573590594b99d166805a06ffe06cecf113071c0c13c490887d5ddfcc374a8e30b9ffab3d13ea9cf92b9acbf5d7f70aef191c00d762aa04c02795ce0637bb6f33966f70e2e721494f289b9bac71a7c22963f87596a0bf48e619838cc85f00a67807b29a32b4db3b0ce0014dfffffa182becdc7992f5a3be580594aaecb2fe26265b2d2c065dd564f5ba69aec0db9604b530d0b13923793d4b534092331d8227219a6149326810237259306c5ca6fd9f2c07ee78370de6f83f52ee481fdbd9e337dd9464ddec901894e31935e64cb317f9201eb6f890fd8b105bed72403417dd0cec2d5769422805f04f0fd12fa6fdcf04900bc41057882e0f26b5192060b8de7c4f01ad492314079604db1a6721157f2648158e41d026f8f4c0c44c901c0f012a2f5d3e9341692034ccf3d3a7fc8f5370406eac2bcd5d61cb4d828e074205bbc58211b026b140721f83517c0699541e2481e14535ee6417efd56c5014b8c991f65cde4cdf80ec4ae6c513c8aff7971c05a0be526ddcdef3526281f1b53cd3ed45897150c022c204f4f9ebce28f86037206b57f9baa5ae051401c2ae636b80a9f37e0806c6c8656a6e21c6230c0d3538282c4b9925938605267a5bb70133913fc30270aedce68a9b365561813f5e9ca049ad2cfe70c0800c28005e7fffc7fff9800017ffff8000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                     exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7563183048) (instOfNatNat (nat_lit 7563183048))) (@OfNat.ofNat Nat (nat_lit 7563775232) (instOfNatNat (nat_lit 7563775232))) (@OfNat.ofNat Nat (nat_lit 232423881127531787399747843954829177106555873766320981276065166815944005969429824363894036884774100819542772445850311275314359907404067960283940292376044291390653442578172095419009422735596687567103426184711357559891141188304006737157047966104599384645124434403284903874324451622754715240823287289109590219110469153590149549893706548528271927168422786719488243908543012138176557595772047788727067782721007716836651853821831904499272055719869975110731503204451836653228331729393194867593837947201224001159394363645484547949211544872709122034986753096089907820373095468916778102028119636324344230296409481833068787180988639430804862446271083641090960303755674362780275098075016355525739509336202431911459578593487358708887092849123766256274168961365901871080530881266038182103290255799903527921553260023906297618110421296908813906970717960580139654012879808233609496442666375588252880882496103166866130807029014237034887649958902951396093100765947573225640386784582243595548319417654408755365981590976365104647276624335108575131120053374927934266589929985177784668348036971115252081022755042511388479622783694992118153981428558674824351581156203007870893423976007512974567291443526737310033682456977172074112587756840766977356175745637702836968437933859353495030312506969295868333852175827327725160090404916935402115752527536696851587379029021377002392273209630620434328370425661574050818505243613927175709088372210267706397749520823555982437650624591524552901947577928830948717665151691241539790426783143428793656429833102600770773574420540519809388223722215680504662195002808380848298280136027923634478139329563363269218378927313882849425451683506303486095213097913606577314498747106490135333823289272946589150093315824628753334566894937443176073621964003101391410637896973975498094200128540146979182329822102725488214715707897086871916263409546685723120609450556720852684321468333482347725693473487080978327387385722105917306149265979951641198471390392342387276221460467528908075538365418344182557152227507899562878333503135390763168479396015052818802178281935911249546662281212113471977225681659107614756475009752254315955485745194744669729165208100041114036368157115257332890414358898574320936052320945994809967039065047260257278455412417077109659660116552126345893768858348792066437387489027839857908282517815078440642665837550378406597746661753101983114543055803244430109057907711463389849202573679856669197910048088748843329243146643440222013742892149986068590920927103181622969489885058539168911071040818087541808193007550590421973498598386252651121469066235618159898520100971723389577026866643563167244008778970322143317772100722718660360349832765500663035137686837596215377234993002065756581736971548353244735695740814022866774794719493360650148198844619241815936220404803944939940396311635877047665757717574783862132734098805063073623228231824575166194196788913587267708930091384833) (instOfNatNat (nat_lit 232423881127531787399747843954829177106555873766320981276065166815944005969429824363894036884774100819542772445850311275314359907404067960283940292376044291390653442578172095419009422735596687567103426184711357559891141188304006737157047966104599384645124434403284903874324451622754715240823287289109590219110469153590149549893706548528271927168422786719488243908543012138176557595772047788727067782721007716836651853821831904499272055719869975110731503204451836653228331729393194867593837947201224001159394363645484547949211544872709122034986753096089907820373095468916778102028119636324344230296409481833068787180988639430804862446271083641090960303755674362780275098075016355525739509336202431911459578593487358708887092849123766256274168961365901871080530881266038182103290255799903527921553260023906297618110421296908813906970717960580139654012879808233609496442666375588252880882496103166866130807029014237034887649958902951396093100765947573225640386784582243595548319417654408755365981590976365104647276624335108575131120053374927934266589929985177784668348036971115252081022755042511388479622783694992118153981428558674824351581156203007870893423976007512974567291443526737310033682456977172074112587756840766977356175745637702836968437933859353495030312506969295868333852175827327725160090404916935402115752527536696851587379029021377002392273209630620434328370425661574050818505243613927175709088372210267706397749520823555982437650624591524552901947577928830948717665151691241539790426783143428793656429833102600770773574420540519809388223722215680504662195002808380848298280136027923634478139329563363269218378927313882849425451683506303486095213097913606577314498747106490135333823289272946589150093315824628753334566894937443176073621964003101391410637896973975498094200128540146979182329822102725488214715707897086871916263409546685723120609450556720852684321468333482347725693473487080978327387385722105917306149265979951641198471390392342387276221460467528908075538365418344182557152227507899562878333503135390763168479396015052818802178281935911249546662281212113471977225681659107614756475009752254315955485745194744669729165208100041114036368157115257332890414358898574320936052320945994809967039065047260257278455412417077109659660116552126345893768858348792066437387489027839857908282517815078440642665837550378406597746661753101983114543055803244430109057907711463389849202573679856669197910048088748843329243146643440222013742892149986068590920927103181622969489885058539168911071040818087541808193007550590421973498598386252651121469066235618159898520100971723389577026866643563167244008778970322143317772100722718660360349832765500663035137686837596215377234993002065756581736971548353244735695740814022866774794719493360650148198844619241815936220404803944939940396311635877047665757717574783862132734098805063073623228231824575166194196788913587267708930091384833)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece234_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece234_q852_oai
