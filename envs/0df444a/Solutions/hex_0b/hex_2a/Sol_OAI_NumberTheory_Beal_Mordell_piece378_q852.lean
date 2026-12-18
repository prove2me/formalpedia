-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece378_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:38:37.071532+00:00
-- url     : https://prove2.me/submissions/2595568a-b094-4e14-9971-179af610f34c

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
private theorem piece378_q852_oai : Chunk 15051134260 15053632356 :=
  certify 0x186b305e9e2b3b8bb086066e892c350106043ef1409b8f2626c049d797208037ab242b39d53ac7410304e41b1f1ff68bd8e1818364d60ddc6250d3c4503798e227724568e6182054f308cab906bde2f4302583feed366265a6482019f1c8a4d9a476ee4052ae32ecd14f55836081a3e329da8816f80ec0a7669bdedcddce6fe081714497cb9d3be3454102fe33f94b8d6cd14ae1814999d6fbfd4bed96c100b3c67718be427e9d81a09a9a0dd469c70ec07ae9c6b3d6d76d99e80bbe5bbf8ac36538645b2c06a6cd4bf3817ca9de81655330cfa3aaacd8fc03d5408152b828932aae4814954523e60ddbb3903d2f3353fabe81c37a037fdbc3918bd429a6114087de421e7c350fd7601dab964fd1d70c065040218e78b917d7009c80aa874edb3c7914b854073bd903096170b32ca53edd7d977300125f3613b528533c0444ca5be981c9d5c8b44a7ae014380fab495caef6d25fbb3d7ceb6f94e569a078da46edbbc4d1073f03a9e89d1f3c60e3eb7c6581d9948c2f2bf56b9e8387b4e1280e023fb4907c9ac0935294367a621ca1ee653b0cf02817a358d3cf1d97b9e74ee9a2e07ada40d54d022fd51246e4b0fc79f804982b2af7d5ee5957bc9033ff7f87fa7b662497afd3db3415085c348c833385bc61906a81a0ab44811ad12cbc4fece77cccc8441b0f248195b24571c6e8596a90c0c2749c44797222043c8f645d02bd14553d34e94172b5291d6fb86c951e378bb28813388d7b200f458dbed4e56c31f99c3e72bcfaffafde94dface4ed9977263041b0ee9cca4b5f6f745a2446781938f693dc4c79edbf38e3c9e1ebb4c89568607147a2305b4f34460ac3855795e27c86a88a07b255a9e356a84c9f22dd6e5fd951000bd640e22ffcc643ace65f5ed76ae3508b243d728a420dba56062ea8a54449b84fa90d89f7724c03f3346711ec2cb5c09fd751303cb2d5a7e24bc882b1120cd844103bc08ee34792ff37207599b701de120c6261c703716308f64a6d0c7204e5958933e385fe4d83240c1b4d5702c6495a80fd442f0c6bfed64ec07f85f119bc64b30e4ce48155e42bc13b92bc0964da66b40397541e806d3735d293183c27f9c9032d3c5ab0fc324672015231b9f9998d2d40b727c419fbccb8b9208078126c4c30b04ad0551c04afec9131be6d2e9e803dcb562fc4d7f62ec087f173dd3ee19c19222804d8a80cebc11f90ec02da47d16e16d6df7603ae05f9b1e5aeb62215240387dca95fb8b60d7601e41b1b2c825ff23b0107bf2fd4b01336db7b92001d6182588a91e4e40989f37a7fddec5c0ae2800ca3e0530d8234b90200145ffffe001a5ffffcecd76eb0c7c8a1f438a03e17b2c42390bc8b7154b00c9afe916a1e696812092059cc0235dc5a61d4e2c700091a7587407dba412638164a5370f99725c21164900d3a96c7c55b5389df814680a25fff8b6532fc028c47a190b2a4e6e0606d1ebe6648d5a459b240a3fbcb3b4a001d51e81ad50c77e947207aec09ea6480a728ac3cb3a281849ea0b063ba5ae1691c08006c800237fff67fff2800017ffff8000580003 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                            exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 15051134260) (instOfNatNat (nat_lit 15051134260))) (@OfNat.ofNat Nat (nat_lit 15053632356) (instOfNatNat (nat_lit 15053632356))) (@OfNat.ofNat Nat (nat_lit 601733188805674367161974557523579477299791055472469841895212681313559574351171972646761216023690456796077100326298862911493533945398007940816723902378571828664453023227121276402995192706952035202941343519847079195640328060030200008172235574618066066404559232099492452825951745159035882071307092519908013704400578781818065292300014650201077521554695212411888270130898366929946500772912548778943605905402423846176940134135762921860280405471945772538470606760083559455344003806296685300909014548341785837459163035106681151121985731958292465552829835360355701721959084426828527604764958476413104300857473133325561227869313892350789457860173196388085914480267197321326186575984622889333353420098866791479895311566013155685214602399061364854555617332900599520213938154857015327374033903032406288079965560006249722920315627936290855401672783436069748910596994804172814492577113412030373048282782951039481164442424275930020750946857930879400430477329943496674811169817059294386665484519490506744173313127989995954117038329443216051403238875202589300093673318279635129969994149351645962918068229049461274643725285924481315452523835550363359959019028781356747211835304251356399106415175643356939225901803017692255866200076706290672352317429027130631076287943688759452865192255188799100520677049090245688790200205010993575120618421726284258632620790836369330120556166940024125889560218140740519761949868091507934648799796706589313539954864971451704520096304342709513103147136502244316143911167780658668972660302675282457533090976997559242424904316353529101518382749656247281189852107643186247537003842023226157839795968750562476567931518426047911025411970126545531562038129087158769166753976410492357274988311646547162933667481576043709582033659045829201181590864351645827014789122503331671137269124380697926967565915719376905818259306920468651909637867112725227970184461031462848406794887256641507622050282309807557054242813989067891859398734361405044444590334223005583846875236074264995201254064060525381356684847722692055465342325564701856462074444669209403830927938905832649031405621909077668229525158427176393927093401707503327023814905123310864524217515311436648079385520132962165955828656802810940888725291246796362928626300785320252822380778586678947748907006409393874795696876066349016469478749023100536356895955636843484999188624972373654195961591589210435448663837136161232745063428141849024229963659331634884251092290636300174815182579671798347627329349985525862927137576065667075459779729373092250578429226474305392491831226607964047112421088532678519014323206394750003598904214290568572746400676225345114735433135273669801605575589388676070083558946853178621352056321321238968290246659) (instOfNatNat (nat_lit 601733188805674367161974557523579477299791055472469841895212681313559574351171972646761216023690456796077100326298862911493533945398007940816723902378571828664453023227121276402995192706952035202941343519847079195640328060030200008172235574618066066404559232099492452825951745159035882071307092519908013704400578781818065292300014650201077521554695212411888270130898366929946500772912548778943605905402423846176940134135762921860280405471945772538470606760083559455344003806296685300909014548341785837459163035106681151121985731958292465552829835360355701721959084426828527604764958476413104300857473133325561227869313892350789457860173196388085914480267197321326186575984622889333353420098866791479895311566013155685214602399061364854555617332900599520213938154857015327374033903032406288079965560006249722920315627936290855401672783436069748910596994804172814492577113412030373048282782951039481164442424275930020750946857930879400430477329943496674811169817059294386665484519490506744173313127989995954117038329443216051403238875202589300093673318279635129969994149351645962918068229049461274643725285924481315452523835550363359959019028781356747211835304251356399106415175643356939225901803017692255866200076706290672352317429027130631076287943688759452865192255188799100520677049090245688790200205010993575120618421726284258632620790836369330120556166940024125889560218140740519761949868091507934648799796706589313539954864971451704520096304342709513103147136502244316143911167780658668972660302675282457533090976997559242424904316353529101518382749656247281189852107643186247537003842023226157839795968750562476567931518426047911025411970126545531562038129087158769166753976410492357274988311646547162933667481576043709582033659045829201181590864351645827014789122503331671137269124380697926967565915719376905818259306920468651909637867112725227970184461031462848406794887256641507622050282309807557054242813989067891859398734361405044444590334223005583846875236074264995201254064060525381356684847722692055465342325564701856462074444669209403830927938905832649031405621909077668229525158427176393927093401707503327023814905123310864524217515311436648079385520132962165955828656802810940888725291246796362928626300785320252822380778586678947748907006409393874795696876066349016469478749023100536356895955636843484999188624972373654195961591589210435448663837136161232745063428141849024229963659331634884251092290636300174815182579671798347627329349985525862927137576065667075459779729373092250578429226474305392491831226607964047112421088532678519014323206394750003598904214290568572746400676225345114735433135273669801605575589388676070083558946853178621352056321321238968290246659)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece378_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece378_q852_oai
