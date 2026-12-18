-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece417_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:39:42.589788+00:00
-- url     : https://prove2.me/submissions/94f3d717-ff76-40f9-9e70-f459668e6cc7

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
private theorem piece417_q852_oai : Chunk 15371549896 15372804500 :=
  certify 0x60010a0001e1a8b05c7addb04876181089b26e2ad017617aed2c0a16ecdf562e067126df9602b3052530fef5273904700e600d22099a54b8e026580eaba058974710ed40a32c037a69872acbafe02ace481760afbdab86353ece24901e454a41f9c0739cba065814b3828b68b74f0b75dc902fd727fcd359b3a58ec920075a75bfbca8b71357524050fe34323a1363681e2803ee71fa0bd37854829c903f21d1ca2e6a3b76f28a060c3d94e19f2b5c13af240c803dc1b1ab184ea4ce480bd4982529c667fadc8c901fd0c8ad675362d8b5f9205bd4131c6dd48817bf0208ca38ca31ebd51a4c920107a350129d9e22165470215dbd962b0be338f5292047d5f86528381dcbb023de6ba35dafd03dbb8a006f54fd5cabfd5a7304026af7f72afc63d8120815bba4ff6240734776c50280744f27d5eef76218a061d5bb3d19511cc7fc30320dc16c38eec0de9e8a04a4e489300cacdbbb011653e049ccccf09648a07d2fc47880111e5af040d4469d1c014f86497e01be3b18a9d3ac263bf0342a24cb173d177a78207f9b346fb1c6cbc9bf03f85d0945ad42f981f81c0cebfd17f16c912fc015c7bdf2a8d07e11208054ee0b59975b801afc0e0732b5c7e4a63b5d232680a4ec612a9c98b73fc101a3fd4ffd4ded167b82073e577c827207bbca7acb01440ac8af86bf19c9f81e32e41627c7eeb8bd007d3fafdd7427912dd825806ba6cab6329f1d6efc0f75f82c4067306976040d0a513f7302f03016cb00f021f08a9d61fcb7a008092a12a374dc29d2c70376cc6684f70d80dd81b222b2fc541cf14ec0363e53113e9c8dbc768e050f7a185200f74abb021b3a19fc277e3197a00b383e32eac6f22eb0c703ac0dbb043cadab7203760023ed59e472e40734e88c831e650b8b62805dc5a51c01324927e524495c01eab41658f3451dc7e5bd1293787d0de803c501e1b19fc8569b86a00c3a5b7db82d0941588c74406db2ee5e9003cda7e7bd6a2fa866bb24c094d3c0f417a09199c843ada08062bc869db1c316b290c4b4c01d66ac4f9a2cef6de17a4bab216b026dc10673402f09576e5f2c3ae43642f36c819767134380bd32dbc004052707a85aa9e19d96079fd71af8fa8d922bf00af97a4cc8ff8f7e7a007af12725eb41c1046233405ed9854188c1587693e82199f96171ab9fc9006098aac4e76884a14acb1ab81c12a4f19993b6cbb2c4562a51c391945228e019c124746fc6050e405c15f89b9a952c19e48e01207263cab90ff601aa3dd30078c57a561fc8d972d53dbf92f1674d70631c0c37371043eb25a8de8054152823255ed8fcea277d5027410e571b62f61c1310f3979a45984f2fc70075b54af28f1208b14a54a2079b68b2b547aadf561196a9266481657139a00069ad563049f8b804300861e866d0c0fda2343a00db201703e3415edaa34bafc302b79e8eb3752a72452a2001c032dc5583cc364faee5a307b468eca2296061f58d11209a6d36cf1402e7a9cef2fda572b8a5fea600b04f86005eaad4b12e09b6552ed385f800f9e37a9d712a0fe19d2635c0d3cb446efdaf556deb9f8a7f0272eb857a8e4b0183a56307a62cfe5df80328c3b826af3650c43653c0281d913d29145d9886361c39bb9ac1b3b1403be886cf8ea8bcd5a08060d027f15669e0c4ec500cf38a4bcf415998f1c700bbe577f62bf00b475c496119610f4a7aceeb8040a63ebee6227b4e4927acc6b47ad403ab8a01fcc828eac6e202a3f01418195f8c05d672ab13493ca03ef712d8d3e28069279407dee25b1a7c500f5758274dbd580597b0193554d8f6686aad100f5758274dbd5705e8fb77a429663219f2d3c03d5d609d36f558c3232e2af1441e383040183ef547a63ac96c1d9c962c81b5fbc621f5e20daebe255b29626d37a34768e960634292abdb6a2e1468e96139a4cdaf017960664204a930e93b9a304034b7e7a6d563b05e12a59dae020c0e1b3340d8cae3e14a94962102a140d7e74e881ea51ee544652b0d44284e96e8aea289dc39206701b1884f2a2d8006780009800078000480003800018000580003 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                       exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 15371549896) (instOfNatNat (nat_lit 15371549896))) (@OfNat.ofNat Nat (nat_lit 15372804500) (instOfNatNat (nat_lit 15372804500))) (@OfNat.ofNat Nat (nat_lit 2088134644108005609536617015147990465781109653499672438943074429274409301663961610781949247241628883221318798743848257363071829966082103477174052614038550636723139901057819156359906628400680934293423095558340513423079494178489305384962822666184770231690875219493360096520503313222184375984177083982901285514807764205388195561831930417904086342404484783107087689254528149238852665029109455375906732930981872530432073349091546784585759554607644473413911837986117814770119524067631875930274770705555615673702626930256799766536538027064656659297858594121943586863004590365473005988043747130449928491518628009043950910323453722926652084126639023542965604327856778042174725181033572033202836128291693628528370690989172039460544271296982703557550613290478025475767561511125522206726210486091690240693099935026483477185618828388858149196956666059978882747159284717460090636944163064037709548529582794610417094407017537985043032936345584554984306748958629886994770420533593514155425750726838605412837138125071723913633558405344588639403881145799872023226882132022766116481613152612330637229880222585139912174995547662293960449594620521941566737269908409075230535170342977449206469580845912049970104157436076653414045118862614816166534005621086352281706417139171323089296283529953075337462722798153816834786781258474057578567769350631170961430538642928795622473916859552419389210110544540285729588840017279151074935659036667629869937705965578182885857538557149081912788600431799533495199785094193363627683355437604672390526696804863488058701992614854207499509636737585996491225801844593558553541796615580965832357775920032027187513435236068913423520992798176872747530104343123103843994168678874637440215425522663145799562981510501611252878838519572238913262800250300426377708397243581202321117729035103856356996085306251854442884405938873442736615505592253592648287117956721440536857981549662978457524049064513523795016027823646844907408545898108920112197623791336484904922924676393366578154232831988996277061508579575994943766285558712994870357220555045357938186631317035175971493402519038306777046503114643357234433673321841099570095236066367627968033646042287311201430954547031396753180181589188286278267153655363155597194808584527251690381268190792476852539446178792014292502078484592350745082493420417671369580845464070680178145400131779483800952749934145136518650506227537675328495798807728945448496072693695811108637816402067642321625878012565697280624209210846160787906393445868907815777222644089867870861598691816671898756821609202043340817761323063915071405611870362286380140721334826913796048973597546814629110164366587508302066264704108110023457096929856426701701454378291276482388963276400788784503146621072566942196050150037688644070075580528313030938286968849698785218004609978525063919779959082934099717651349073566227267414712031970528678544423258142096530019885877782627115030052572442583975274472519135428720848645078632284076009787645691652816790274048013294026881531198156843221325872079368305764903777052958267535598701437850641123809202760469555450413306028357954058952190492986010531344686235828406011930720318409432030699344303524176768538121666080352175281134530391496536249893148690779283102809329373588668362953010515739519704079556983646987175207762627004303083707942560254830468886398755244460065166728612339250264281064721120865128064367250979533043869226721580382208559967620158128438640381544536074371586383900697007300339501018711980951617334429503450105291482673272771670260697663949727721696114859705308258773911643595735043) (instOfNatNat (nat_lit 2088134644108005609536617015147990465781109653499672438943074429274409301663961610781949247241628883221318798743848257363071829966082103477174052614038550636723139901057819156359906628400680934293423095558340513423079494178489305384962822666184770231690875219493360096520503313222184375984177083982901285514807764205388195561831930417904086342404484783107087689254528149238852665029109455375906732930981872530432073349091546784585759554607644473413911837986117814770119524067631875930274770705555615673702626930256799766536538027064656659297858594121943586863004590365473005988043747130449928491518628009043950910323453722926652084126639023542965604327856778042174725181033572033202836128291693628528370690989172039460544271296982703557550613290478025475767561511125522206726210486091690240693099935026483477185618828388858149196956666059978882747159284717460090636944163064037709548529582794610417094407017537985043032936345584554984306748958629886994770420533593514155425750726838605412837138125071723913633558405344588639403881145799872023226882132022766116481613152612330637229880222585139912174995547662293960449594620521941566737269908409075230535170342977449206469580845912049970104157436076653414045118862614816166534005621086352281706417139171323089296283529953075337462722798153816834786781258474057578567769350631170961430538642928795622473916859552419389210110544540285729588840017279151074935659036667629869937705965578182885857538557149081912788600431799533495199785094193363627683355437604672390526696804863488058701992614854207499509636737585996491225801844593558553541796615580965832357775920032027187513435236068913423520992798176872747530104343123103843994168678874637440215425522663145799562981510501611252878838519572238913262800250300426377708397243581202321117729035103856356996085306251854442884405938873442736615505592253592648287117956721440536857981549662978457524049064513523795016027823646844907408545898108920112197623791336484904922924676393366578154232831988996277061508579575994943766285558712994870357220555045357938186631317035175971493402519038306777046503114643357234433673321841099570095236066367627968033646042287311201430954547031396753180181589188286278267153655363155597194808584527251690381268190792476852539446178792014292502078484592350745082493420417671369580845464070680178145400131779483800952749934145136518650506227537675328495798807728945448496072693695811108637816402067642321625878012565697280624209210846160787906393445868907815777222644089867870861598691816671898756821609202043340817761323063915071405611870362286380140721334826913796048973597546814629110164366587508302066264704108110023457096929856426701701454378291276482388963276400788784503146621072566942196050150037688644070075580528313030938286968849698785218004609978525063919779959082934099717651349073566227267414712031970528678544423258142096530019885877782627115030052572442583975274472519135428720848645078632284076009787645691652816790274048013294026881531198156843221325872079368305764903777052958267535598701437850641123809202760469555450413306028357954058952190492986010531344686235828406011930720318409432030699344303524176768538121666080352175281134530391496536249893148690779283102809329373588668362953010515739519704079556983646987175207762627004303083707942560254830468886398755244460065166728612339250264281064721120865128064367250979533043869226721580382208559967620158128438640381544536074371586383900697007300339501018711980951617334429503450105291482673272771670260697663949727721696114859705308258773911643595735043)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece417_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece417_q852_oai
