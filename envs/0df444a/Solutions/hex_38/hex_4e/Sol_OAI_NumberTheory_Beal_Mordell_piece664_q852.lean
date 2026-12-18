-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece664_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:48:06.417288+00:00
-- url     : https://prove2.me/submissions/04717d98-e9f7-4fd1-9215-f39208fd5662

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
private theorem piece664_q852_oai : Chunk 37859555112 37877645160 :=
  certify 0x3b22d45b501dcbebefc030157252bc407ab9e5e48034d2d5ab66e3d9eec0804376c7f97fdd6fce2816c9e78e1be829f705cc900f50bd67e20697f9882040010c0001183b4db320f8ae65687cb00a9f92179d3f0fa9eae381a308591167d779d2151c0370d64adcc1192cf186012ea955ca7339775931402e32bd71103aaed17e07406082781793073f0404052d3f3baf88b96018e0166793f2aa973bdfbf0044ea364ea339047ed63800c4a0a147212fc5bd001f9dd29244e69ae2d8a004f33c55497402aef402625fa234388b014a2a3cea8122d0b1c7b61b4cb880029800011955d7adee45151b162805e1ff81d4a9c803333c9039df8414aa817f341fe380e4d3b1dc4c58e9b970c03b75644cc35f466dc628109c3af2397273ebe8572c0dca257eca30af8e17e0320f491dd7fd2b18fc300fb9f20894d488f5df81f3d3aab9b931200070c0330d2df92061981c802fbbf332b52b232730c01ec128e62553291c6ee2806c805b016cf4f3dc4adbffc7e1e8c64b1631205096073d55d6d4105946910408002880001fb6e29fbf0df46ad3f8e068576ab6c551f458b04088ece20758f51536eb8e005a75c9686a5748e7b1400878c45f976a64ef608027035234f00443b0e6b2c0eb1e5e6c9c5ed5e34819603a461263bc8974caf40c684740fa1a351e836281b679888207af9a799c50394ecd15f32587e01a18046e9de916dad0172eac0275c09f00f43bf139826dee0a46eea8a39cfc8cac700a773078a268ae8c98206f332a3bb703b0ccbf00649953ae8bb7f372040013c000001d23ef0ee6318113e12402a9898767977f827a8e4818b92113d4806dae92c500e5dd09aea4563ab8441e78073a47e3b0690fa2241007927e0be0ebb07626e380271593594f0452f86c4f1676c06a1761f0b841b65fc0013bffffe99b146dafc41ae4dc303332c8c365dfe6097a0356ffa214caf743ee2c7027eea48cf7a4f1829be380093f5e60e57f18f9671c02469179b388434466a2818eb69f3d3ba10accc10166d1648db1d2ae122180a202d28df330218ec0ccd3c737c6718c397e05ca12f2c02f2e9f2c4f240c56afd0e2e1c7faa34ee681aab081ae2a41ed36fc035b27f2c7e1673570d796002bd63c48f834576f40c413705a5cec7b529e64818c9a62fb33de7aaec01e30bfd6ee3958cc9d8e00ccd2ef0f91baf52191403bd84efc3e33b73760671fa4f5e642d4f7c06b340cccbde7dd582462aa0804d6c71ed91ae889b0a72595c0a2057b726b4c39a7b84e554a2258c784b8b1c0d679e599285a2acd7e061130b8ff428c458abf240cd8f3836654d105de8050985e1abfb62ff47efd54c034680d598cbd865c400133ffffcc48bd4a4f05ec36f41240d8035737944e90087fd96046b7274770ec6ac534300febbdd48d4818f9de2381b14b782b12807e2cfc021e8d9d7388078b37e07fcb602e203bbb165c303ba314dbca3ed8a061ce58107f8ddbf2cc5b516fc08002680006800057fffd80003800018000b80009 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                 exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 37859555112) (instOfNatNat (nat_lit 37859555112))) (@OfNat.ofNat Nat (nat_lit 37877645160) (instOfNatNat (nat_lit 37877645160))) (@OfNat.ofNat Nat (nat_lit 13196375405038325284274795967709336779749773784250038957976151064715325775311251864830572134676919923712123030314203490840027763512923126732194128707131370254446191236477186777753313989131367351141295142400975314330264576297705418115496636972357851826538637165609996981391223019387977258165464928914441087249675254513830552568178089196966220099918546881771318780162797130834835515598127473398627490030684162223710523658596659010344557501256138084388490146369769315809928230513722383801815232679482632985192287012010308908369123307588520998490550038055338765062410841724250748203644924049867980635671493750872066205611637519868389902788746294275480190990857582533046834935534939315696698919810531752791145524035955079415443745145958566649997689572759691308486576044667710146699393166383947208175894025946013844000270461811481126036361392259851911933593862088741297916825381512327874195621697782997810245358378863725679575280266677961223222445704110943247869422445597330770050510681000436386033374858031095141374465543155057620009448631971261203370213569220462134418833446426057685250277883589035836135328654375410210596313771014570977856226463085166107636712926125903424049390629449346349798148785512724018606508127967543130465331716125736294863327518234928586666805135436243843961865320333860051610017813561026447371708586008406516559049346057685951381415803681569068599203565467039993595931210270373242372035687242319310221986235931874505738969032464174351235458240123157302703522059904442162068750679827302620368838960821066909219078256818735344408458926613728440568434979057213350825799751820933423670785944886266949099670308908543906474080671259479389238263358354559403305506695817356971546990696795612735303375123799837195062952273494946033122724101509575447414534569780452450695430662119202040277874805331148046829089353265931416985082601171490026036403484657449789908589205075625853808152900644749054022550234082996036722107683592286178176969359719573460517951600112578651358518949032124351945794201909645949670576114112199002116899211127240867748540890756809591016089321166999284805716242952672687351674821029306998620176892488260453135997448591416136919952779895188902366090059106274407057368779589066983642122108340636448904309211888292927408989553389909751797413584143821625543574747420293638304654639597535411845621731649430418705792855306856415292092664554873021756910903504419211252712216030637010959028408105580969780956247878433500129096023793573076686543721076758559428738855582378282644503726827191240733093748883010526239651959603966005971088877747988875285815787674381081930887072402687565317537801) (instOfNatNat (nat_lit 13196375405038325284274795967709336779749773784250038957976151064715325775311251864830572134676919923712123030314203490840027763512923126732194128707131370254446191236477186777753313989131367351141295142400975314330264576297705418115496636972357851826538637165609996981391223019387977258165464928914441087249675254513830552568178089196966220099918546881771318780162797130834835515598127473398627490030684162223710523658596659010344557501256138084388490146369769315809928230513722383801815232679482632985192287012010308908369123307588520998490550038055338765062410841724250748203644924049867980635671493750872066205611637519868389902788746294275480190990857582533046834935534939315696698919810531752791145524035955079415443745145958566649997689572759691308486576044667710146699393166383947208175894025946013844000270461811481126036361392259851911933593862088741297916825381512327874195621697782997810245358378863725679575280266677961223222445704110943247869422445597330770050510681000436386033374858031095141374465543155057620009448631971261203370213569220462134418833446426057685250277883589035836135328654375410210596313771014570977856226463085166107636712926125903424049390629449346349798148785512724018606508127967543130465331716125736294863327518234928586666805135436243843961865320333860051610017813561026447371708586008406516559049346057685951381415803681569068599203565467039993595931210270373242372035687242319310221986235931874505738969032464174351235458240123157302703522059904442162068750679827302620368838960821066909219078256818735344408458926613728440568434979057213350825799751820933423670785944886266949099670308908543906474080671259479389238263358354559403305506695817356971546990696795612735303375123799837195062952273494946033122724101509575447414534569780452450695430662119202040277874805331148046829089353265931416985082601171490026036403484657449789908589205075625853808152900644749054022550234082996036722107683592286178176969359719573460517951600112578651358518949032124351945794201909645949670576114112199002116899211127240867748540890756809591016089321166999284805716242952672687351674821029306998620176892488260453135997448591416136919952779895188902366090059106274407057368779589066983642122108340636448904309211888292927408989553389909751797413584143821625543574747420293638304654639597535411845621731649430418705792855306856415292092664554873021756910903504419211252712216030637010959028408105580969780956247878433500129096023793573076686543721076758559428738855582378282644503726827191240733093748883010526239651959603966005971088877747988875285815787674381081930887072402687565317537801)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece664_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece664_q852_oai
