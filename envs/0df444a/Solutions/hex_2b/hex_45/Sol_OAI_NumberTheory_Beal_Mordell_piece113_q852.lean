-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece113_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T02:57:08.472729+00:00
-- url     : https://prove2.me/submissions/f7faa63e-de27-42d0-8562-ee75c99d4a2a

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
private theorem piece113_q852_oai : Chunk 3802070884 3802668984 :=
  certify 0x2c59c2737adf2c25e0c5027219112d1e9eb0d7a04b12584ae7456d8385d4b03a93e0b658a05a0532dc361324f980d9c3025c04690b4b3cc9bc9822a204a8c8876653907b7027a463e01fe2e94d42329a04bc1dcf3b162c7b03430283f4d1e7f13f45de8ede7aad9f385fc603ae22a53292d7ac7557ee3f78b23e7b93361aa81399b7bbe77d7084ebd9603d8cd348e98af64e4812547f8faf7a0cc3902748ae2a3dcdb9b41f0a58136905639f25a58efd91c08f7225ad771ceebc1ae9604c76264e7bef714e40905424b287828660c5b69e0471e0a2efe2c4f0596d24091262fc28d545d317d24813ba83088d3a5d59b70c0a5b3ccfa3e4b5aa360296044e74d2060d35b97d0409b6ce88b3d34b317986056a41b4ff9850701343025f67184f6daf0aec123812777be5939c8c199fd1c06d01aea9bacc892518605d60a60b3fe08dc0d4302a2db8934f8387d00c8a0417fcd7b8cf7c95fb147021b864bceb0240f5b2d9205a88a54799dacedd351408c22395b36265641ab648129d8792a0c082ab482d2c09bc804510ec04b4e98a480f6c06231f8a1605e2b49021c42cf99f81c573767a58136f3b3299fb5a631aa52c0a03013455fd50c677329606b48fe01279d9091f51240b01f5d64d7a2b5d044e9604baee290b3486abad430146eb4e7a6509302dca381308c8d2ba4c9461885b2c0aced0ea977a0a79f8be9603c47fd081882f32ad36f34089f5a3edd37e71ca944a680f8c5e0af46bfa6eff8ccd03fa234336b8ba67068204014a401024928cf3281c2cc2e01d34f024d86d4c4fe2c7dbe76e58124d2662c3574496b1cb2c09d49c69dd6bdd6ccf66480fd8970fe8f254cfad372c0c3c3616e51ee10d5e816032c7a653de5345c51cd027b8d284e6e33d281f81371de0e1b92468a80b1c0915420ba591ccf34f88e047de0dcc11c009b7ad7ecf02440596fb89a4adbdf811e8f09564f08eba8a3d53c086628569dda5adf97e03a81760eb8558788b514098f53d6ebbaa67916e2812f5808529c28ae3e66c902c44a57766a73df54de658124959ca9dab2099c66490200c0600876264efdb51a9a9eb7aba581382b67df97aae0608d1cd0374a8a82852932c466a381262eec3ed310179be50d3c0756cb2b6ce9268f82da480c82930566c2eb7271450266b79b26f90ee80ad0258178e826c1be42a97fcd1c09b16032ed6217378f9e48187b1b1b7ed75fa13d026828707672f10982e6381470c016e02527293d0247d33e2675ff22288692046ff0c0bca5c8e6cf4080313802bd7ffd27ffce800017ffff8000280000 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 3802070884) (instOfNatNat (nat_lit 3802070884))) (@OfNat.ofNat Nat (nat_lit 3802668984) (instOfNatNat (nat_lit 3802668984))) (@OfNat.ofNat Nat (nat_lit 548160006878734227986181587921611740078923070498495553613879524557398709201787632174194430060557446669005224131563105871208967659697166164330638554636170545338066564138608957280581310374620571309011215898975744956138664607771072936022329943563755935924218907995823003509412670654739986566220109372244024384145872665683941161542794668048644580131190528639311869126211630173850372992497664247697909664746590210655022046367676867388253669673911373388267981800660681359970691681440149649336717024613779171803558561012179577973891017048765754933974186548040586012856815070635347203837725481560725010791253753056779029304606257952882756002901742483500011509349048456048326605162223502434511984229332307080400855212278810207184307961824687515604896731769285607639922005991375391843579092344007460310888629696377400210747155179810215332692512044977830600397501968608449173097003549312747245587396804030848428326096181845984693828442835041533853397317655233014907443431606279423917699358347569270676374810535116927048510562778965196461786211443604067391353810103066656044360070583408262722176095658844983788696903308062193664169720928352064262063473595754471052145960489153072358682644462358284807974533554282569608995146823994097799163383293123597900131386966159288720179765607222769841979083560005985964486615523872485033134527423731888228790185262273930365582860513599787201187578241456639823911476980874582546876475238575155778060090981644270720354297808550622007324295460997089085988007688054585159065765421963854816621689235676535945172362717222642830670428093514635384996218966285968402972026980073027430401950526764431748021395495921439340133634437075346314742651916191273119769702932288783526296616316092739599355662072044026481184760208096656548951087964905964552152716439296566332828855061558090600951437600774906228878599186063459411513375298828529828695324999157803883310024673023032390876534328343833950467772886443873926866413902803564167195861706683948604181286141078766654753092941339627823063317576399081249617945947512776574356712567346694173466960820372427061001548384160155796797370106097974649258015274832418032767012925758573449382619015263417882980897761316135665812625248947955360369052633354404488887617561257385365966568599880990720) (instOfNatNat (nat_lit 548160006878734227986181587921611740078923070498495553613879524557398709201787632174194430060557446669005224131563105871208967659697166164330638554636170545338066564138608957280581310374620571309011215898975744956138664607771072936022329943563755935924218907995823003509412670654739986566220109372244024384145872665683941161542794668048644580131190528639311869126211630173850372992497664247697909664746590210655022046367676867388253669673911373388267981800660681359970691681440149649336717024613779171803558561012179577973891017048765754933974186548040586012856815070635347203837725481560725010791253753056779029304606257952882756002901742483500011509349048456048326605162223502434511984229332307080400855212278810207184307961824687515604896731769285607639922005991375391843579092344007460310888629696377400210747155179810215332692512044977830600397501968608449173097003549312747245587396804030848428326096181845984693828442835041533853397317655233014907443431606279423917699358347569270676374810535116927048510562778965196461786211443604067391353810103066656044360070583408262722176095658844983788696903308062193664169720928352064262063473595754471052145960489153072358682644462358284807974533554282569608995146823994097799163383293123597900131386966159288720179765607222769841979083560005985964486615523872485033134527423731888228790185262273930365582860513599787201187578241456639823911476980874582546876475238575155778060090981644270720354297808550622007324295460997089085988007688054585159065765421963854816621689235676535945172362717222642830670428093514635384996218966285968402972026980073027430401950526764431748021395495921439340133634437075346314742651916191273119769702932288783526296616316092739599355662072044026481184760208096656548951087964905964552152716439296566332828855061558090600951437600774906228878599186063459411513375298828529828695324999157803883310024673023032390876534328343833950467772886443873926866413902803564167195861706683948604181286141078766654753092941339627823063317576399081249617945947512776574356712567346694173466960820372427061001548384160155796797370106097974649258015274832418032767012925758573449382619015263417882980897761316135665812625248947955360369052633354404488887617561257385365966568599880990720)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece113_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece113_q852_oai
