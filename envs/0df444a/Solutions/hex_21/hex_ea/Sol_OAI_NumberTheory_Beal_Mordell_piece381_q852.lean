-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece381_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:38:40.349344+00:00
-- url     : https://prove2.me/submissions/b95206fc-cb8e-4d3b-8f11-dabd4d9fb6b9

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
private theorem piece381_q852_oai : Chunk 15060762052 15063226644 :=
  certify 0x33a0305bff72ec28fb91c08f025cf7fe5fcc3566280ae600e5dfae70d4bf0c03422a0fba66e81a056280df4163e9ccfebc0e3d37f7dc414f0c2686027ef116598c48453711405e50af23d2b7a2432080f1d4f5b0c8e33da050c0a7cee907d2ca168b7e0407e16bbca656cf2bf027f969fc308bb760f8202b260b97fdb80e9825c70249072606f76658d5f80032b4afcf92862670312c0f0894d97ae01988760068577fe5fea54d40cbb26c1ce4e43a454d996053bd1de0799bc0ebe3140247b63d51ad735a7601011566537fc53eec11403d9211d5acebda0760699c4aa843d954227040031c5ccc9c27829760186c0c5fdc6dbc59a80512d70074c3e6e0f3567f71f80342f17b3a2c76a6430376c11d66b6f1e6ee28a0085f82a318cfcd2d60c5eed702285111ef2dad597dda8029db0c9a2622af0cd02c09a5cf8de32595d808757bfceb384fa610a98d1006ac419c271e7b5b78151af6c6092b4333d02854e0e2f5d50f34a8200d05d1998ffbd47d039dd53009a4a30f1d178669df0b57b460b0c9c083a4700895db27d4f9118df88aca2061471f34a36a38d3b37101b12ad9423bf0e280fa3b5bd8b4522cc01d3f53ce728c50439e2805525dd6a1652fedc038d18731af6b67994228071946e3a8723ece029613c0934d0dc85e0c186c7090a630d93b70dcf3490378280f641827e139f802a20dc6d39d5df2396c75102407fe9913e8b997ac0c0f7c2d3b9264dae9e24ecb4a5e225eb76cb00f23b56127e72e9f182007431539f8efff5b998ccf01909837e65e68ddb767706340dbe1cc3c3da3cd03a78ffb0085759a6284189dcd5e94373040e21fb6d82b1ba36e01e84e0570103822bb000540109953d55c6c721a54ed586f13d00a1bde3d2769609fc02ca781fe600e494a7c534f43ed4c6149d43fa4ccaa581a54d3f3b9c5330d6d5e471f0f75eb87205abc8e3e1eebd70e40276a73b93e87efb24b8960766de815c22e89da9cee4fa1fbec92e2581d9b7a05708b0800467ffff800617fffff77aad8a7754eee0f379604e87c0e827323660165240729b1d47ccb75200b12480bd7bb8005b0109df9ac901ebf7bc2ab364dd2e279202ec6ca9edec5169d5312403f3ee27b9bb2a71097a481f21f618054ac5956bec900484a0546a281bb1d68a05cd47850399136ab33140c24b44d2ad9046ebdc6480ae696564778609b66b1c0d8b53a640a5999f5fd24807738c2a773e4966f4d490099243e12d8c144c0a638082e467573129c46ef11c025d7d86f7193cc5b5e2816f2a0b5efc50b14ca4500e3fad4b95e6adb37b638105248ea7fb6b6e8810c0e243529f7f58104de80bf91c38cf9b87c5d34503ae89d3c536e6906ce18148385ebfd396ba2df0c0d200caf32ca1ca315a281675587d5873c22f441024ef5474fb86ba615a181d1c575df50e2a3b0c1010e790ea3a40f0d4c82053c57103779708d6f0401b3cbce9f1804e5c80d404bdf9b17df7390310dd551d1d2606a64bc9a01a1cad3bf78446a63f02dbabc3defca1025df8078c7976ac0c6a69cfc0daea33862939f1b760188a6c08825531a7a9acb033428acacb2f76279f81a539e6fcb71138e4d71c01fe0d98ea0f20ea5e81805a10e9d7b3f58ec03f90006a60f363d9e81a8fc04af33768c67171c0ec1d8850fd0a06605725f65610dd4c2e40800628001e7fffe7fffa800017ffff8000580003 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                              exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 15060762052) (instOfNatNat (nat_lit 15060762052))) (@OfNat.ofNat Nat (nat_lit 15063226644) (instOfNatNat (nat_lit 15063226644))) (@OfNat.ofNat Nat (nat_lit 9327042063116737634816736496702251787049363977384221724824120512650507253089966899752248084124248694662080227775570148627539884491477215981111937913473082629369812845563074191452690612906339495496705756089646442804395283885714595051238851145404101311961840659998152606543197042590266319938659766638771837080086432817138599608305408083372336161181693860853669767947066656005168380435842193325353467190380883432554370960191769864023193127888333077683136945739879202628295476778789802190997347269105198559559282121148313938482965821914006682594446452209673651807591742738405630224414614279907426289088559353596843056038930368638466077915758691049079625024218533085107337794718310674951978069255092155263185663157415257681084166501192485035105360240858840450378110498680444494358562427729836963821148559729905465261829542735373436627390215886382951245738891302179677352381190141986554296467485189768543665671410905247729614689641673399509403122481582556378791831617053640322591706845103559934930015108780450804769559907237179563873639393608931310185053639735925408907278325313945120511406175465215075139420797553766620496074525419225602391688583023029777631067542892186022212211279625169073940940741339125177236696917735631789295609593179305503464860464881974429424832920888150002291918058885846826146486975617726403584776872131721157087002999391766495321758503744228865037902832236168771339240477141386039716460301075786592069376832119825868247121088345525579028194256558767391921117493631472658384429886037039045833161395387737166050465972696040026075215689892461719805610022888624106273041256336602699651318746603650195874921688297819834075568298386441661148378933948236149905805742939862396610181720509287727742716292335666994932827377692130518739439197226835453527907858108569933528733051663341104323206864392379520410824340145570565194688287246279840495544093533966099999447869833602382192413266516204931397517922641237795235490936411845769620287592844163218135528925269498617414613567530634403830395247488507916846336948519498103150373301539186867303254750130908200098827486424305839070685191058153725126404579595943689661891756120326739736131411421799627461285452304108734273545318927776711350783065568096689465892077160609365040692748405557661126538673539309732960053820711499227329617836725491446568966387445005000780963431962757767191703840045321528849864706311047653246757891043360473792104956996180592417219809303009869269077900246078278362475636353297562835350675843606725064664491558463968585799600961674928083820991498950937044833251237192974800310748378103543906404796976364786380370210823607531018442670705244608930458025314237435049795648844862930583625827450327098751773522206301060515738240484917038773522599037911261013351387414450424444676452118910729891667483892767644014279416955713803325722144262289584168661934688027464244248056901880455249995641932439603865606488016783913313642659114042604133368009109886860990611459) (instOfNatNat (nat_lit 9327042063116737634816736496702251787049363977384221724824120512650507253089966899752248084124248694662080227775570148627539884491477215981111937913473082629369812845563074191452690612906339495496705756089646442804395283885714595051238851145404101311961840659998152606543197042590266319938659766638771837080086432817138599608305408083372336161181693860853669767947066656005168380435842193325353467190380883432554370960191769864023193127888333077683136945739879202628295476778789802190997347269105198559559282121148313938482965821914006682594446452209673651807591742738405630224414614279907426289088559353596843056038930368638466077915758691049079625024218533085107337794718310674951978069255092155263185663157415257681084166501192485035105360240858840450378110498680444494358562427729836963821148559729905465261829542735373436627390215886382951245738891302179677352381190141986554296467485189768543665671410905247729614689641673399509403122481582556378791831617053640322591706845103559934930015108780450804769559907237179563873639393608931310185053639735925408907278325313945120511406175465215075139420797553766620496074525419225602391688583023029777631067542892186022212211279625169073940940741339125177236696917735631789295609593179305503464860464881974429424832920888150002291918058885846826146486975617726403584776872131721157087002999391766495321758503744228865037902832236168771339240477141386039716460301075786592069376832119825868247121088345525579028194256558767391921117493631472658384429886037039045833161395387737166050465972696040026075215689892461719805610022888624106273041256336602699651318746603650195874921688297819834075568298386441661148378933948236149905805742939862396610181720509287727742716292335666994932827377692130518739439197226835453527907858108569933528733051663341104323206864392379520410824340145570565194688287246279840495544093533966099999447869833602382192413266516204931397517922641237795235490936411845769620287592844163218135528925269498617414613567530634403830395247488507916846336948519498103150373301539186867303254750130908200098827486424305839070685191058153725126404579595943689661891756120326739736131411421799627461285452304108734273545318927776711350783065568096689465892077160609365040692748405557661126538673539309732960053820711499227329617836725491446568966387445005000780963431962757767191703840045321528849864706311047653246757891043360473792104956996180592417219809303009869269077900246078278362475636353297562835350675843606725064664491558463968585799600961674928083820991498950937044833251237192974800310748378103543906404796976364786380370210823607531018442670705244608930458025314237435049795648844862930583625827450327098751773522206301060515738240484917038773522599037911261013351387414450424444676452118910729891667483892767644014279416955713803325722144262289584168661934688027464244248056901880455249995641932439603865606488016783913313642659114042604133368009109886860990611459)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece381_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece381_q852_oai
