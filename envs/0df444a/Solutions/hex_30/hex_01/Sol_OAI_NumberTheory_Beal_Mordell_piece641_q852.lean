-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece641_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:47:38.059034+00:00
-- url     : https://prove2.me/submissions/af132a58-c0ad-4a36-b322-e9149e3cedc4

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
private theorem piece641_q852_oai : Chunk 34556650276 34575459836 :=
  certify 0x230ec4293c45b6f25c0c900d4188bb27a16e35170ddc6b8058e75bf9eb73934f4b5a56f08d4a24e944165807fe4af5c0151f1f4da3eed500ed08cbb31669f69ca83002872fb7b8941d49dbc59a00aaf3695576d6d12d28b3405060749ac79e5e54133dbf0085002c358e5f552de180a0c0505f283000431f138a866bdb7ca0c0436e1a3b997a376df283014168a0c02aed14a3c76b9866a0c0d65ebd296abf5da400094000315461d1e9fbfec50eb7cb00e9c7ce28b146873a8f920006e1be0dd2f35045a47003d40765b3115ecee58a00420b21ac8ab2166bf00a8d13e747dd23539f8184cae606433d6bacfc0b88ffd57f215f82ced396016d437bbe817ef0ef40cd1f84fdd0cc4ed82a648047310121049f0de0d1c903063bc2662b13ffd3e1806ab9664c18aabca893a73c029fdbcbc1d9cd86b000630000a18a34ab53705c049fbc9017208ff38fa941bfabe38035b36a93a82bf4abb71c060601d2b36236e0e12171c30341d93729b140d1d7a03100a886d4ea4224bf0044c946ec30720190e18036caa2259bb5c5ebd0182f02caff17b03c5f807fd6c9198b269cb9013e498820254b01057e380e82139d262fa192a6450037ffff96af13b401f80257c86aab8b86fb901953b20432edc36a007b40e2978ae7c0bb032ac674d6c3e6b195be381f7a5cd1fad0cb1019bef9f2c2e4735195079a078bb33dde3bcdb3bb0098fb89ea07e1244591401ab806b10482af68abdc1ff76e630b1233f1860166f3c2578fed7ef5c73d28db004983bb45569cc3dd7f0005f00007b7dc03b078d980659cf2c03d1ea066eff08e72286480a27a44a23b86d60d5c50219e0e60db0b8cd20a180a4149aff6d10ba3bd00ea594d9b30c16db802c3d11c8254cdbc6fc0cbf75fb3325bb8c38b6481cb45cfc9599a9eb90056f7296fe4ef35b80610137d6d9d24bd5f4500cf9e61609e1ba0874b3516b8066a07c54da859738fc3e8c2f819d196ba3b909a01a8da8eabc6d2eda000b600004f52701ffb0d3ea62c4e58186361b0370fdafc4cf1c09e21609777af4e44a62811d182182b87802faf5c903c6fb2add42bf496d5e38112ba07d322c70a8bd01f82503d5ef68412bee38181a5fe3d3eeb915cc100a11769d64582f558e18020cfd56d96651c0af0c0e611ea0524b4bda816331838599315cc2c1012dde23a471dd68750638197b9fa9bf35768bd87c90206ffec0c1b428317a012897c1fc48af8fbb00d76ff7297c84697201c222c181a16575bee34b008dd5dcac75c9d9817bbece8a73bc1cc76f1c0401eb6fc9d3c0b6e057184983a36130fce7ccb009c35be064d27a01b8200b630578f5a8d78c7d140a28391cfbcabc937604001640000369beb1a85316d4135c7018de3a6c44ea768c6d8a0520d3615f01a6858d040c8d84ed0d823b6e5d86003b20545d1c0d8bf1b14088e733c7ff6607f9a08055ee897929146925c51c00625730f233e9c47600db42f427091996e40212b7e83815a031209e48044b87a42fcc222eec01bb6e06b2d56e8f974e16881b9985b0221702cbc8002a7fffe84a15c8bee17750eb86065de9b549a26c4f2ecccb03fb731eed46cea3d376381857bfcc970d8551775c902d58be90eee89f7ac68a01ffc6ec5de57127dbf0356f60f062d571d0b8200e69df13545835b6f406ee6b967a70157b57e05a47d0c9cb61abb3bf00b99e26e8c74baa7cde3813554f2dbf4f9ee10071c009cb485022bfd6603d07a273105b85abb00f280a438bbf460b7a04533592ff2be5e14fc3006eb3ba991fefe95373f67eb80aff375f9f23d9edbd33b77c5aa0057ce6cb648062fbebc852a7cfa6fc01eeb33ec4b690a59f22e6807ec5ed8b503c6cb7da27dc60a54594bae62803ad7d3c19b1c51874ec90317fd2fab08061171f400143fffe6284fd814dae3af085f240800278001e800077fffe80006800048000a80008 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                  exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 34556650276) (instOfNatNat (nat_lit 34556650276))) (@OfNat.ofNat Nat (nat_lit 34575459836) (instOfNatNat (nat_lit 34575459836))) (@OfNat.ofNat Nat (nat_lit 2940185081222798491792140076811609740787619476436371695653880295764821603818307280339306688951037879307652247041295724324902835076811481466491794203029044531584703856553295706254617304098297552348599394688878147579424931004055515848564078854396735784127138124174435482479676358163677323850932486875486063804746652228936566050688709908848943416377518173527292764953662632011358437314800788486745482570472816580018641229093190632635452107802572059407830676301523375885470950518871544869793250797741659247670382885276544560952571484742724263592283852616708780944604131557571340893468056797370769345918039905888944503953429295008133634908250504776528038709615002712726205707925866504794361436221129283567005395311690420152800600165984228941785658507618214227160463684618947724277084529804916340213730300479988857872560696383254069585096670937787778633287564461446093595317247485711640163538749447079983152355105782682956247622995723813392385160145831233192979916433617963895227600282572749489027860962721459810100657634116207552704780452161583319179094810687103423570368295406207338999623361987765601811345243180775266132835718472694383602275980936073295021567794208048452120313224585401318111210640788863228494058136998341946707853321580494808617547055815530469589129138454031348871401826652397763347379787425553888205752599281975127804607849639052378710182400093389149827527858545415146523933178997740067710485951888706577023154101924279740258469047110531604879587967046166708216276605117509662232261546905349518693820047474063591408752877197006215856750495390327020274402916000190596313288887201463760447199327153054016828871514838150664991560674221185436571793812675235180164180746122720617607087575542313417701019763870957368575591073827053642700615756732150332000720584512646356167089781553136537162111229960138382282504468650738516712706969437151406760846552594920258927752238778459147980306506605197569892007884153076501049035533770242123372718269701275765542297588744620208502685102639473446556978703518130310692183023052233341684315778615183845176728831684779620073251932460605621292354238498184638698687950705153914964509386023949169396406401000009201143834381986032171975456670290985633490631702710645720514565287888147445369526853474164116604371201456277265340320177019968092589853412319537709001868090957258465854242165541464767908051933552430073125570178219710538784018619601722991016387942000417396128922197725943081804398221074085744391789212942334086922309683883887890024567075162950805548329649012256865467331246935038303834034878352273317147651422979634852646638171374271255802026399353001132784402535672459196481162194740265229333091941091596164567529030045324178838363140020933708693077286972574044928619429716968061228330837692247714823783167203868179804505513140009294384424863978588065822213689858666757087917817627642628698953348786108701318720013597003128206597499016842090453645865559019793816336154954513471600501847162716681500291643681120150918190771620261107977690002266821571863413740925517100564725660400594478940628489103156053452063131104750658135318855534230311077736326400812825126053197657676797203949153604371776800819688692144525589479489116693562812008523068995151220404464739856452958510487399880580571996769608753707917948173605134435834094812633534944774933988617593615346876714676617812107447842649063035666590848365599954305032) (instOfNatNat (nat_lit 2940185081222798491792140076811609740787619476436371695653880295764821603818307280339306688951037879307652247041295724324902835076811481466491794203029044531584703856553295706254617304098297552348599394688878147579424931004055515848564078854396735784127138124174435482479676358163677323850932486875486063804746652228936566050688709908848943416377518173527292764953662632011358437314800788486745482570472816580018641229093190632635452107802572059407830676301523375885470950518871544869793250797741659247670382885276544560952571484742724263592283852616708780944604131557571340893468056797370769345918039905888944503953429295008133634908250504776528038709615002712726205707925866504794361436221129283567005395311690420152800600165984228941785658507618214227160463684618947724277084529804916340213730300479988857872560696383254069585096670937787778633287564461446093595317247485711640163538749447079983152355105782682956247622995723813392385160145831233192979916433617963895227600282572749489027860962721459810100657634116207552704780452161583319179094810687103423570368295406207338999623361987765601811345243180775266132835718472694383602275980936073295021567794208048452120313224585401318111210640788863228494058136998341946707853321580494808617547055815530469589129138454031348871401826652397763347379787425553888205752599281975127804607849639052378710182400093389149827527858545415146523933178997740067710485951888706577023154101924279740258469047110531604879587967046166708216276605117509662232261546905349518693820047474063591408752877197006215856750495390327020274402916000190596313288887201463760447199327153054016828871514838150664991560674221185436571793812675235180164180746122720617607087575542313417701019763870957368575591073827053642700615756732150332000720584512646356167089781553136537162111229960138382282504468650738516712706969437151406760846552594920258927752238778459147980306506605197569892007884153076501049035533770242123372718269701275765542297588744620208502685102639473446556978703518130310692183023052233341684315778615183845176728831684779620073251932460605621292354238498184638698687950705153914964509386023949169396406401000009201143834381986032171975456670290985633490631702710645720514565287888147445369526853474164116604371201456277265340320177019968092589853412319537709001868090957258465854242165541464767908051933552430073125570178219710538784018619601722991016387942000417396128922197725943081804398221074085744391789212942334086922309683883887890024567075162950805548329649012256865467331246935038303834034878352273317147651422979634852646638171374271255802026399353001132784402535672459196481162194740265229333091941091596164567529030045324178838363140020933708693077286972574044928619429716968061228330837692247714823783167203868179804505513140009294384424863978588065822213689858666757087917817627642628698953348786108701318720013597003128206597499016842090453645865559019793816336154954513471600501847162716681500291643681120150918190771620261107977690002266821571863413740925517100564725660400594478940628489103156053452063131104750658135318855534230311077736326400812825126053197657676797203949153604371776800819688692144525589479489116693562812008523068995151220404464739856452958510487399880580571996769608753707917948173605134435834094812633534944774933988617593615346876714676617812107447842649063035666590848365599954305032)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece641_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece641_q852_oai
