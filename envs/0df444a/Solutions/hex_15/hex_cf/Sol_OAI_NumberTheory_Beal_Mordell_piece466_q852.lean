-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece466_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:41:27.379297+00:00
-- url     : https://prove2.me/submissions/8b9d7f71-adb6-4b27-96b3-bca71072e881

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
private theorem piece466_q852_oai : Chunk 19232483688 19241470952 :=
  certify 0x13547ae366767d07edf8e0134db270a740c3a5e7c701ffff5fff8bd4275a2ef1021ac581a581c313116d1e51cbbb1ab2c06783cd40cd6775c098e4803f12f50e75a2357d10490372ba2b27877d2d0428a064e2ed67f33b8f8bfb1408cdd328c3ab1c7c6a6280605460b486bc7f5bd032d34f10d4f837db818f05b97b4ee24cdfb0c0c412b78acb32155840959e038336f8fee5b17b70018747da65521691772e581c649ee4d8250c4eec0c0e32408e2f4d827fa281c0c07e7c7397d19681b6062809a1918bedaeb3403f0c0faba9acce904de4ae62817ea78131bc720afc1c5017da83c306a93d14ace381f62abc84e83f212d2c502ad0e99546bb0e567a238180c03bac20f1e94ed5dbc0a480ae359810f88ab80170c9015b912a397ad655b1be381ac4ec90498240de0dbc900c6f1d69a69502bc3a6380414c2419dc14f82ec028dcc65479bcbd35e78e0713a0783fbd079f410c7030a86e75410adb3efdae580d6ea3f138cb256a0e7b2c051795407d8e43acc6b8e0400243fff0e095f745990984de3f007aa86073158be22638a067638402d44d2c3cc4c7006b81e0990882a7ef9b920400253ffefc74953defb8f32068b1409f6a5332ba329e026e2819a7886659bcd2cc00372c069c2414bebdbd122d860613d728b8a667e674c3034aa1114ad1e762978207ccf4ff7513de62e40e0605c68ebfd4e23336283c700972bc08319963d012e380bd74ce4d3ae60ef7a2c902da984211590cefa96365819c3615cbf37fa06ec032df3d21645f11345b8e0687bff88bbf55fdacdfcb0313d8c8b1d372a4501a38100098fffdbfc2880f1e5cebb63e7c903290db82d8ea3e8ae98a067b9e36a7a871ba78b4700b0eafa911f7ed824a18038b61b51a0fd96293f1c0c858612ebcfadeee0fb960400280dd2d143e24586cb0189b5c1c35af9365867e5802c97a64bb0b6fc3279b2c02138f4e32fabca676e296040027bffffda69c2afc382df7ec6fd3409d47f62016e319b4ae281820c873c4ba1029f70c08a6bfa12053ff76645e48111c0a35f9a8d82b2f7c90332cc742361df742d4192040029400051f52102657350b4ba9bcb03f849ac466a3a25063292063170092eaedb248b430343fcc2fadeef7340a8a04daa0bf92921eea73040800558002a7fff27ffea80004800028000680004 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                            exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 19232483688) (instOfNatNat (nat_lit 19232483688))) (@OfNat.ofNat Nat (nat_lit 19241470952) (instOfNatNat (nat_lit 19241470952))) (@OfNat.ofNat Nat (nat_lit 43315426742354552131855885453253117039465038446909424982486547331303417309664374478463799075378752140466893908790684121685623952206621142407019878172032381282051808372141918720087029726838423262813742774049635259523418813465079647708940449121855076961384517615851789767895986929001539082060126738407301912196630819818553272284382131000888346649763968738249446056802762257033662864444420309290250377225562053982445721232390971122059237063819273869625997735292936428746889076976121454122301713442870951605599815307553017988146150683543775592511099999872492299615295802985087091587117392368724787133213585128070296501160521279088975746318306533301078757306869239833977553648339074265876773111519727271772311420043590985251937526268412474645338742422217278472511844658654337632845717957839043168473582188836996618692231060274491333523254088060471799815772938462996294662060878541358287787727117998557690849995782099050371123628461183717041973519680990697760365122846855646653634303860573205490351189075969057724094788694016738568579161675497485217652947445419580732691892732485039540951878854056479798588836344646546075867386139278482252954071031921795823389766764572925765515394409667721249234202869706034592843295705168904673257212362524908775553537372117746921576713879534991881990614834285575636315025065764698254676551434642893436773211428808767539960880671517610600027903303452825357714886214991995326608665800979375443836542276667361980154147264799948258205952801514962699411992769999135841294172435148121072251605024199130597923430490741190746812974033911701748449946955167356427976073694405580963983663754325986450137788891709929565329059065130891139302437606327663575660574255993437829478428113365704794283461821889196181510362286562221157796180355913493992202424055360402118063537756817130158576529214400090892566262798851778207338768548737201925115049475735429732853186938592740176018843098153498702284380634482229247916353829981752147144899909450991740865522391501292178425615491077619202312087197983886783743454522643054596) (instOfNatNat (nat_lit 43315426742354552131855885453253117039465038446909424982486547331303417309664374478463799075378752140466893908790684121685623952206621142407019878172032381282051808372141918720087029726838423262813742774049635259523418813465079647708940449121855076961384517615851789767895986929001539082060126738407301912196630819818553272284382131000888346649763968738249446056802762257033662864444420309290250377225562053982445721232390971122059237063819273869625997735292936428746889076976121454122301713442870951605599815307553017988146150683543775592511099999872492299615295802985087091587117392368724787133213585128070296501160521279088975746318306533301078757306869239833977553648339074265876773111519727271772311420043590985251937526268412474645338742422217278472511844658654337632845717957839043168473582188836996618692231060274491333523254088060471799815772938462996294662060878541358287787727117998557690849995782099050371123628461183717041973519680990697760365122846855646653634303860573205490351189075969057724094788694016738568579161675497485217652947445419580732691892732485039540951878854056479798588836344646546075867386139278482252954071031921795823389766764572925765515394409667721249234202869706034592843295705168904673257212362524908775553537372117746921576713879534991881990614834285575636315025065764698254676551434642893436773211428808767539960880671517610600027903303452825357714886214991995326608665800979375443836542276667361980154147264799948258205952801514962699411992769999135841294172435148121072251605024199130597923430490741190746812974033911701748449946955167356427976073694405580963983663754325986450137788891709929565329059065130891139302437606327663575660574255993437829478428113365704794283461821889196181510362286562221157796180355913493992202424055360402118063537756817130158576529214400090892566262798851778207338768548737201925115049475735429732853186938592740176018843098153498702284380634482229247916353829981752147144899909450991740865522391501292178425615491077619202312087197983886783743454522643054596)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece466_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece466_q852_oai
