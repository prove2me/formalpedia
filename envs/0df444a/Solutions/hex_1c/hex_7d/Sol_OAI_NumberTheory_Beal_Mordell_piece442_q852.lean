-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece442_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:40:33.865901+00:00
-- url     : https://prove2.me/submissions/03cd4e43-37d3-4efc-88ce-a583002c85bb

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
private theorem piece442_q852_oai : Chunk 18812253036 18818252296 :=
  certify 0x70251fa5c6a20e0eda9cea20182e59ac6383ff37003641f0218d6c8a9b28f472b2017cb013ae99f0d36ec544801dd5dc02877a1805a9ab2348928ae00031ffffe00139ffffcdbdd76c3be72fa839e380755e1ebe1e0e83d25852c013c584dcc8b86061286060b5d32322a03e095bd4b02b0a2c5d5a9da64139d658112bc14a8cc063c604c72c0ffe773c19822e5227e05abb6eacf0e35fdb3f01c566189d627345c85a3811d6f94cc76551833fd1c0c29b30f1754c01f1e18e03896294cf7d3a82a14301c416d85e1e85ae9d80f328dc39e89e50825c503ca39ea1d13b626198201cc8c082dda94177d04048d04d22da62c8f7600942d61726853fa4f400826106c5096c00b7e00c7668eaed63f660bd47008319b06d07e79d526180bfb9e43e24eac011c088ecf86ffebdfea480e42b5dfcb022d74ec07ea9597cbaebb430648e0615cde4704940371ff313318df36268b61b5b605c5950bdb2580bb6feec7030a20d3775bfa0e9a01756c8c9055c39cb62766d5702225cdacdb366669e05cebbf66c5bacfe649cb00fc21f3f843443ec91ed9a00fdba7279611aeea8c790977d1501808e8a013546ed57151ee3e343004ca8189637659c63b2601cc1dba545f040274051765b6c203f8b0fec6c802dece77941bfa2cebf815a14b3dda61ba87e8e00a71fee9cc8fb20350403552c3b0c76d3c59e2d74aa806e3cbe3131de2138f01aca1c95af57feff5a3aa206566db7eb724b35750ddd1ab116fb983a28085a3533f28c5b2590c503221ac928810398720197399e66959d1a859a13440c1db96edad0925a6e78945ce94b56763e0f1c02f649614204d7b55c66651785f714c05240e856de0f52d7ac3328606d14598562972f00507e9573386c35078ba581b45166158a5cbb3e4d38daa3d669baece280441782109644eb7cf0c03a986cff6e53cb102adbea606c0b0ec1a5f2ae8a64e0e0ed162965fa5c96981b02c3b0697cab53f0eb018942a72b5e809d9eb65a38004e7ffff872a61f8f57c423de864804ad97b61f7ae4a2bd00150db2e50da9955d81b318ec8a7c8876b7e98cd00bcef36fcba052b97a0768988c2e2d15a8e932cb000793bfa5e0fb41f02edc706d81781d5e0a0e9d957bcfc1cdaaf701bac85ffe3b7e98192a0e963558ace0e8682e5b1eb46b67a067c481a29da6aa00139fffffc6dfcc893259d251f92580c5c24932ee0c89ea43b4d00919a65befdc9b5d1e8a01ccafb79421b7e6a78fcb001c6a2cfd360d35a4a180365d7b20a721686c0d1c05357eb8db98623dd948e037215763f85b10b73f0099987158a484734f8202b80f73bf93b86b4f404a7105bf6801819c80c1a9570a7348b4926f1c0c1b39b599a7ce845a080ed8c72d5fa3f3c52ebc90365a03d7aebd060987e92061325730b57147eed5140c3cc873f088e5e0068fcdc7e7c2479b6e6cb039eb441f079359f75c95272931391a569724016d9734820e27a4318746881f29dbfda7ac76b4e7727491a76934bd52fa38120038973a4ff64dc00191af024079b5a822e76a606ab5c362d16fcc398004e8000d800027fffc800017ffff8000680004 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                           exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 18812253036) (instOfNatNat (nat_lit 18812253036))) (@OfNat.ofNat Nat (nat_lit 18818252296) (instOfNatNat (nat_lit 18818252296))) (@OfNat.ofNat Nat (nat_lit 58773389540648556481898240674712239287782879849957217845244223990990016697472281156761351452130015752622927839344129102440741488733738485332069356347841796044724482134765877025653496853438329246588553115936197879820443877467021984247996380698341406886407961684087076929364600588302825369905822796115435402621940963118325986952381867995542090608024497070135030307736608896175169850558329317408014685629047317873924747656798928701297079229936421512744328963140293314732310824989390621149398983994684232521354854963696327442122596316461971107950842778644039670554859693973972526307701932873587446563868712652596884936328243082847935393217990860032039417452017948004388457206527339311085267955255807956876066697585537387914803610415898951475844110928649782430484326766116920164242580857802161841105833057319113309169476738502434725338615011711778164439339297546139403406223445890391086629269116057987743290626805592494240025751101229937109050358413803533112862931757458078550870782845665253524534856707103083163630312978794619557645733053511879897436354333692634492979051764731496554453504777267410731177006818248904855276970091334661744341159613409114860030326469932836547758635688842711324855890145274298000776014000860876849022286198244573459220417080314714928704215069790775817631567841508384573208267142687528900673710990984011218159554299614593479383392448361836258915150503852297074386281186412897667337190863232109145097324457519063274344335628895491881729408145327811138323745106982386943433707308900866085086475330431410432040356950068626955909686266765748666558841936569307948928107381573521575531186842467101505080135937093775832748155424989530827080678092825534555915425872921228007432781053612429261184277195061751572556920134720473133432439304660284121800183561725001736637324251587578708531640294695802960931911320540069044973757783601054187755812729390045862276415187664031641542227328928461686282488928834998229437201728993727694061939066909606791156490522383744482048577464803453259795034115582688559044416908392817818953044467167313280662845773162830268244268292317222649697579899796525831650130485909803449178311021666152658887488628035095736275031752320136059757478376314324864382447227387739612630924107927504343735965863007884498920223912567685031039737464533891503989174988370870744416727475082590444383138042983514047876095001660243829518054119600447095790639670253282046223006514820123780949248378054495368192767780089844263613486651168210815232299556160519871228190996841661525419145018142566182793569098108575388303830635853672521909990266680670069229065099597504195084289195022815784212616908171488926785505825096056659038685785276175271709154217295643408526978252192881511733475481758294064362946564) (instOfNatNat (nat_lit 58773389540648556481898240674712239287782879849957217845244223990990016697472281156761351452130015752622927839344129102440741488733738485332069356347841796044724482134765877025653496853438329246588553115936197879820443877467021984247996380698341406886407961684087076929364600588302825369905822796115435402621940963118325986952381867995542090608024497070135030307736608896175169850558329317408014685629047317873924747656798928701297079229936421512744328963140293314732310824989390621149398983994684232521354854963696327442122596316461971107950842778644039670554859693973972526307701932873587446563868712652596884936328243082847935393217990860032039417452017948004388457206527339311085267955255807956876066697585537387914803610415898951475844110928649782430484326766116920164242580857802161841105833057319113309169476738502434725338615011711778164439339297546139403406223445890391086629269116057987743290626805592494240025751101229937109050358413803533112862931757458078550870782845665253524534856707103083163630312978794619557645733053511879897436354333692634492979051764731496554453504777267410731177006818248904855276970091334661744341159613409114860030326469932836547758635688842711324855890145274298000776014000860876849022286198244573459220417080314714928704215069790775817631567841508384573208267142687528900673710990984011218159554299614593479383392448361836258915150503852297074386281186412897667337190863232109145097324457519063274344335628895491881729408145327811138323745106982386943433707308900866085086475330431410432040356950068626955909686266765748666558841936569307948928107381573521575531186842467101505080135937093775832748155424989530827080678092825534555915425872921228007432781053612429261184277195061751572556920134720473133432439304660284121800183561725001736637324251587578708531640294695802960931911320540069044973757783601054187755812729390045862276415187664031641542227328928461686282488928834998229437201728993727694061939066909606791156490522383744482048577464803453259795034115582688559044416908392817818953044467167313280662845773162830268244268292317222649697579899796525831650130485909803449178311021666152658887488628035095736275031752320136059757478376314324864382447227387739612630924107927504343735965863007884498920223912567685031039737464533891503989174988370870744416727475082590444383138042983514047876095001660243829518054119600447095790639670253282046223006514820123780949248378054495368192767780089844263613486651168210815232299556160519871228190996841661525419145018142566182793569098108575388303830635853672521909990266680670069229065099597504195084289195022815784212616908171488926785505825096056659038685785276175271709154217295643408526978252192881511733475481758294064362946564)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece442_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece442_q852_oai
