-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece532_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:43:54.112638+00:00
-- url     : https://prove2.me/submissions/0c35bfbf-c4be-4b6c-bef4-439da661cef2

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
private theorem piece532_q852_oai : Chunk 23178176480 23185375244 :=
  certify 0x1574576a43e3335c64be96046710091e34f015c3f02000620005bb66bba1de22df92f4ee58054bb4cb54004fb4a7c5022d8234239b2bd1f32180717c4c44c773d8fbeac900740d7f8f0599da5a2181093e7d15fd53c6794c5035b5e8cb500e33579a18013cdd5141af3f0ca6c501ab8f1c8ed39006f3c8a01e4ca27c6159a8cc5c30137b25d01811df83b6181b6a00c9a2b1a1d96fc00701d7e184ef52c95a26680b8ecf2f7ffa6d7b6fc05d8002fdf42ffb9c81e589b85be2daee0ec039896f548f230ca83b2481cd2e33e492131d585c50390eb78842f0a16a006710637f1a86ad2f404ff5ad2f4b3db55c8003f2710bfda93f6ff4500b430f63e36d2ef5d81000a300028c3773289fd7491282c50113b00ec378e2f9c15ee581b1acecbb33cf8695f54903f2497ac6df1ee30388a01cec2baec9350da3d60cb00c1c395c29bb1f14268a00bc6d303ccae83a016924023cb9f37d6ace408a0804ff0bd494d37c3f4c1013304112601507139f80ad5184b7b309f114531c01a1c5fc580c09ad896280cdb0a015f368358d411c0bb05f40991d332dcf6280ac0d60f786fae8ee4100c6e8f5b3c2fd04d028a0678f09a3a34a9a483f031dc5c8d7cba79db818bcce4193cefc142410018ac33924d04f3720611d0197973ea6dfbf01e8e76a76b85727f007a580cd58dee84ec76874a3f2c00576215388a0828b7e07a3858b94c8495e71a924056dc278b9ba5a531e8050f8a5692ddbc34fb652c071e37cadbd93ad547e044915a2642f99a0e4032c310b9c5b3cff41e69602d3b0165de2814ec3b47021e2ca71ab86a189d803698d9d3fb4840540e4900290382158c01111d813f2818fc73ad53a8e4503a26f8e66a487467203ef5ac080c65e128134700732cea4d2a9fc9b81e0fdacd14fe1cb501e37f5bd96e32de5d8071cb22cceab6d3984d1c089aaf91232afc377b2280642b5f7c864ef8db1b2ad55001add697a1cd7cb71f8e98cdc8bfb1cc47e4302001420004b1a9db600a254c27a73e58063e7910e08fddc55c1005a2c4a55870210a71638006aedfffd5f8685b70c03970383762a9c99e218e00767aeaf65a5d3d64f140d26bc69358b38969e80935e476b419a7656b0c00d742d6ce2433df37e0341d83dda5c0cc22f04075786b748107c85c81ad93a9b1f9ed2fbab752c0d68579aa791494579d8e06de1242c7a798d065c3024056e748b385cfdd81b762fcb1cf97dd6ec03458362838e15ff76069a5ba3a74c73b094b14017d7c1070beba6006c7fe9ac819c199e2352055bb8fceafc1f6249fad134aa38068ecf9a28a59216e5051fe2dd01a76d0551502e1d71f8a38d38b760bbdeefc3002e7e657b1ad8d6d121810009f000200fcf29fcbdbaf56d1e12c039f1fa6b3f6a3bdf45a48076fba6c88026e0decfc9031956a97d72e43fa1a2380618920ba193da59aebd2c02e6df8678d70629c73a4811579b0615d37d6b9724900fe5d83438ce263f768a018a14bc198ba6b6a904701b4ed6187f4e9b2768204b48d3e4058775a633c703b98abc69154b449ef8a01db90e57792a93f3b005de0fa019849354518a01a8e927119b795bafd1403e1ceee18e038c35de2819e32bd635cfaf8f5a4501f87512e1c9eae443e8a0730e3366be8b1d903f00f5fbb0e443c13139f8149b0e087ae6c8c99c1018a38950986163344e1802883f0cd219e4234c1000203cfe36d7b693a2b658052a41e3ce098e0aec08004e800268000e8000880005800038000780005 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                          exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 23178176480) (instOfNatNat (nat_lit 23178176480))) (@OfNat.ofNat Nat (nat_lit 23185375244) (instOfNatNat (nat_lit 23185375244))) (@OfNat.ofNat Nat (nat_lit 126332156500288320907558534571673193290523844631656175586108291982744845209330526291936110359091689364652213467032274196785942999664052667898345075487577896555015967186830838193979713211483664643733426019489327669911600806280748717250321811481999711996735872538388891469631717622777296487828400872221967222463174221949003274826965283100043223469045275999455405650260095075439741045129957437301495424681006765393088674745133337047857364644781283608576171901109244734989287459224953880493836724231905070976505945633674816814455256272760886644398431234069991277071910970187128376690788494258683303304375124258794424986251734672255302782845998823396742607978592524208655454957149925863172224893958089926484706509408452300121875436015133152208865196762447039980823031658303064798880844059580790383805460140247914497141838977077394262034156974245274235410267809288754459109516363751126837104000692261141009383791702522818348802363836451553968430648924278439606039202901173379251676720414297682718331192824344335389873548054043492878856686594581780724776684515280520280309872403338822730093592894531225531453144100990361341052424217757141187036934698976260804781051871132750763220723542746218173075818700057260823078817310983455049320225411208460905904328654415752125823804264654894297451778076231829163623945019939916566175619493228447101140900331117630860707665945695785246315654446835491111059913713150711284920487305623906377240789609434545553047882331027698686315541741798893426224114279362718982261186388316090254498003913607530977168547615427138754762742450883318222950311193422483282008611415878430691510255288034548508357888898861343597916966899148112263517337406796687696846366745641754157869740728491607458599960368875809782636614394871453205084720027559782642068643301604819170765806184641090574366787557549654702883115735969255155239766324804164511651031110683814285707782051871011595527189389794099997272796786206381230591591543443218320329483081382780959905936781086102655229007453705309686044705534900453003215986642533661757669456655170185552409191744127183493362850576894276428400493609078800394977923592956983872980628408551448704834671685548172185868472211429628661342724883799411756564598161762205140776873911505810628406717426887142583438594461955751347449138915327454006357535729299736787721457246485746035266687419137598477229835146872583945159711034152678081142928948224762617932478952395702959778515438067236034192538868772997882952413838692497193343275818608167008836099598759291870349172481176798861994329166764891064111762676762983650643346009201279069868842654795597179669059501919518527466003245603892120121131853211323655635782931597627315083934292723004893144615924738815377966556342694697393979540065691797888827506646437063639666356318667999338699615652769902374542445624770149126708625434881800591459111485813118673543343685111848219412046067754246669034132191104409893109981450228453475204594260124998260598764597721147101443135642651459877711393286487059755231345339375123722166016435846300822354264069) (instOfNatNat (nat_lit 126332156500288320907558534571673193290523844631656175586108291982744845209330526291936110359091689364652213467032274196785942999664052667898345075487577896555015967186830838193979713211483664643733426019489327669911600806280748717250321811481999711996735872538388891469631717622777296487828400872221967222463174221949003274826965283100043223469045275999455405650260095075439741045129957437301495424681006765393088674745133337047857364644781283608576171901109244734989287459224953880493836724231905070976505945633674816814455256272760886644398431234069991277071910970187128376690788494258683303304375124258794424986251734672255302782845998823396742607978592524208655454957149925863172224893958089926484706509408452300121875436015133152208865196762447039980823031658303064798880844059580790383805460140247914497141838977077394262034156974245274235410267809288754459109516363751126837104000692261141009383791702522818348802363836451553968430648924278439606039202901173379251676720414297682718331192824344335389873548054043492878856686594581780724776684515280520280309872403338822730093592894531225531453144100990361341052424217757141187036934698976260804781051871132750763220723542746218173075818700057260823078817310983455049320225411208460905904328654415752125823804264654894297451778076231829163623945019939916566175619493228447101140900331117630860707665945695785246315654446835491111059913713150711284920487305623906377240789609434545553047882331027698686315541741798893426224114279362718982261186388316090254498003913607530977168547615427138754762742450883318222950311193422483282008611415878430691510255288034548508357888898861343597916966899148112263517337406796687696846366745641754157869740728491607458599960368875809782636614394871453205084720027559782642068643301604819170765806184641090574366787557549654702883115735969255155239766324804164511651031110683814285707782051871011595527189389794099997272796786206381230591591543443218320329483081382780959905936781086102655229007453705309686044705534900453003215986642533661757669456655170185552409191744127183493362850576894276428400493609078800394977923592956983872980628408551448704834671685548172185868472211429628661342724883799411756564598161762205140776873911505810628406717426887142583438594461955751347449138915327454006357535729299736787721457246485746035266687419137598477229835146872583945159711034152678081142928948224762617932478952395702959778515438067236034192538868772997882952413838692497193343275818608167008836099598759291870349172481176798861994329166764891064111762676762983650643346009201279069868842654795597179669059501919518527466003245603892120121131853211323655635782931597627315083934292723004893144615924738815377966556342694697393979540065691797888827506646437063639666356318667999338699615652769902374542445624770149126708625434881800591459111485813118673543343685111848219412046067754246669034132191104409893109981450228453475204594260124998260598764597721147101443135642651459877711393286487059755231345339375123722166016435846300822354264069)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece532_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece532_q852_oai
