-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece296_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:35:31.168678+00:00
-- url     : https://prove2.me/submissions/c5d62fb4-0529-474f-b519-274e13e80daa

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
private theorem piece296_q852_oai : Chunk 7717773312 7718851828 :=
  certify 0xa9d901f8d07df55cdc3014ec80fc683efaae6e1804273854aec8dfe0797c90112ea0ab928a576a77d09693655283da35c9039344374838e82965f805c67114152a6f41cb08cd10206ecaf43cd37870f484246e91fab9c47fd10206ecaf43cd36ac0c060607f8fbc86511410351ec702514b816bbb48ef15f80644bc2673530d11a74cb3c047c36bbe07f1f65f1912f099cd4c34469d32cf002020b799e53641ef2dba4973b8b50008fecf9116f0ae3552fce9815090614b8c23acbd4ef6cfa3dca0ccb73e2818e2a171990b7a31bd00cc099d43547efeb75f59a06c1aa21cb7c2b307bf4c8babe7b421298600f4d4f32f1022abaf4010ae78e21d959fe5150e6804bab5427ed2ab1702eec9a8329c2d97e00a5703b6dc5571d327724d8db03e60576c103d15f71f82c38cd50ad304f5f203340267fc42ead2647842588f989cae875d1cd00ccd3a28711a012c31b16aeb805d42f1b353edc16ebf2f8f51415ea198aeedf2da600649f6ac7903ac3739335e673a47489619396074570efa83dadc9f3040351a5058ef93c857b246f36c805a7dfd65267933b8f4188d8c62f2b13c5c7596a6b807d87adceda4e84053c12ed69bf0f5779201f61eb73b692fd07333642f2ce3ff398e019b34247249ddc46acc43440d022b34a7fcc15a7e66cd091c9277711ab310d102978155c87d51b13c6134bacef62725dfcb00a771b5d7721c0df7b8a0164c68731384a313bf00d6957713444df0fe6b17cdb2073a96f31983633b6ecad87809fe7eed2fc58e581c06f6a11884accc7cbde74a44e32525f80a7e8548b0a9aa6ee9d85ff4cd193757e480350fc87824ce4cfbd00d8159352cd35311afec6daa01c7ec66cb0fc66d3901c9b9ed86b57f04c2039e03bb02539460aac91ef0900c6b6c352036e581c1937841936812dc01b2a36e6b5073cf9eed6681db55216973a92cb72db61c0ccd6d2364ae28080ecad760a4a724cf0edc9269db0d963805bc05c75feccab53c233ff5c01572c0c8f9bbc4575e8df763a6be9edfe51ffb3440aea4f70396d4740fcad07d4a1d016730c0176457957524e3c9d3d7896921f2f0c500e7167701c0b6c191d7920114c77d27a69b13eec4bffb6400182062d5163216de0ae2a9f5a627b2f775ce43540ca928904271e586e119429d55147a5542b1c01ee41884e599cfc0c9dc36ef496871c023c69445c01495a804df87e6774c08d8363433c0f9b5510e0f0958662b124a3c9cc991f36c5001565137c9498283014180a0c05060283014180a0bd5060282cd32edbb6ddc5bd8cf8201413e00471c264ebb007336237fd2d6179de999a07c427a1598d2b340659dc1d137a6ed0cb64807e0c80d1cb785f31581d812e611601e78085008126850fb85fc10085ae43d5f2c8b25888b7d7b2003bd60cc551b56fbaf8799283628e47ccd07330e98029b472a7d86ab4148b84c9a4f0b5a5a18e041f6d4b13a2b5411a49c8a1b9b93d66381ddc85bfc14f9076efc029bbc9582846ed1be1e3a6a80e4f42d4391faacb63919339f45b14d029628171b7543b6baab221b399723c9193c17e06b9d46f9a96a4fc62175282b0a0b8a00f693f4395efa8377040162acd95bd473e8636bd46a802ca2de126981b0e402aaf2b4c8b746cd179207014fd111a9aac4df87040c4efbcbf78200c3099e7a8238002080005800c58000375cc9c77713fa9460376680f8c3ba03ced2f35a077cd01779cf5a1a527724d820386684053b0bcecafd140bf0538ec124f3bf23f99603446e925b78ddf10c3cf3408270f125eb099ce4620e681388ec222969ef26ff532c03579f2ec92f7d2eea379604d3ff975074887b89134b021795c19fbc9988d37b49a017fc04cba1867c32b47240800c4800b2800058000180002800008000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                        exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7717773312) (instOfNatNat (nat_lit 7717773312))) (@OfNat.ofNat Nat (nat_lit 7718851828) (instOfNatNat (nat_lit 7718851828))) (@OfNat.ofNat Nat (nat_lit 111885139419867978634574480017174427351290976436540979070256721786384222347717350107634152057791853166692107343944531001727281649410942095425529043919359518426255933487984846746958298919167551040901811092312065371009599815027115465329066410855652741877564818011720588249699791505728223324632637344320147337695411036495626562094436773494969672654018480847834776843086803526144633121985879316977425667188779182411423182627336941419909611965434955900582006704294801708035330955662144637150084209080773478066160977327079967330982587623999636990339256603073474632428126309322844655858011064904833224240612632515538603769951426977666216899048863912348988375298557668515622688867949288357773284150436096382029170953966244917982429857669319273332385419126166636522777865670513815271321527913487822013894621486437076128228180963768284884224986684705091650614616695834667886810441026582616802249496866717045282276129627649694103606507414988920702928606677660707474472683532330513319821545376231354043366603618196078017290387841082802757800523867297791252543286680756327202950512012207782577583035633097379548809000457588881325582935132878479800010353591078854855402955611600276817136546786685736267555670035846312198056249613433767729776044141430818446303182480835172293994201747103071370852504253724834699181211863796898240716496320809588953969130298159004207523668627482384038642539128736822945245567421445006188606612100926160437451267474969964268457548799524221442325692740065877335254101378267298715222007201440143245860209239574569171648215482011758499961146476737830370917354780122316351756400248457910790377855421157207330885256493189117487866340756279811796973278380063391360407296187955810309445548228525641723903415729872097771981910540878269379704468937800813293627359829809242494717186573834806779855428242648521228240685871567672794554814477689074071199987852527828792364918593988109290914120550207646805036056728578853016116905729943943017010868549998702887361589840587120745430188246464537656475134446046614809994314762524676291987401229436578335826323455057677834704077394348050399183695819582102903201186634801131802566796223853236285575582772593481367223797554407613756897192443931713372642485761754803457401443776895455234070233166232740517005941879461855260675429566001560408037718982620214794424872976261972749084625110440169818451973273419790299602614281747104683818339604331541676945667875244822215412691936199552545629360225943912083272371432574843168585962013519403423033945774898424692577130808486224157480701443141591031043717741389369221729928084369857052395902911875445556061382073032379971747297396374733824612897268161529010252416185290773972248945969623940519497452526954159549966110419945929416606295962125893065218366353093286127789243494021435522276282619175188923253116023999360427396734131630406573453696248762945438424721925977889411501594740635476960987505820585142759027938901985311867589137922376737565097537201481463465342593404357380253075907752561899827663237819163252181063098485480835075693739598767443268199687635900037132116479931690221104910546974682695593127802480957166342986774931465847824195022848915146924848523484239996630587434671256777967979368318048634471262611101343063775159673288290835714902186028532478944192375721258114140864513) (instOfNatNat (nat_lit 111885139419867978634574480017174427351290976436540979070256721786384222347717350107634152057791853166692107343944531001727281649410942095425529043919359518426255933487984846746958298919167551040901811092312065371009599815027115465329066410855652741877564818011720588249699791505728223324632637344320147337695411036495626562094436773494969672654018480847834776843086803526144633121985879316977425667188779182411423182627336941419909611965434955900582006704294801708035330955662144637150084209080773478066160977327079967330982587623999636990339256603073474632428126309322844655858011064904833224240612632515538603769951426977666216899048863912348988375298557668515622688867949288357773284150436096382029170953966244917982429857669319273332385419126166636522777865670513815271321527913487822013894621486437076128228180963768284884224986684705091650614616695834667886810441026582616802249496866717045282276129627649694103606507414988920702928606677660707474472683532330513319821545376231354043366603618196078017290387841082802757800523867297791252543286680756327202950512012207782577583035633097379548809000457588881325582935132878479800010353591078854855402955611600276817136546786685736267555670035846312198056249613433767729776044141430818446303182480835172293994201747103071370852504253724834699181211863796898240716496320809588953969130298159004207523668627482384038642539128736822945245567421445006188606612100926160437451267474969964268457548799524221442325692740065877335254101378267298715222007201440143245860209239574569171648215482011758499961146476737830370917354780122316351756400248457910790377855421157207330885256493189117487866340756279811796973278380063391360407296187955810309445548228525641723903415729872097771981910540878269379704468937800813293627359829809242494717186573834806779855428242648521228240685871567672794554814477689074071199987852527828792364918593988109290914120550207646805036056728578853016116905729943943017010868549998702887361589840587120745430188246464537656475134446046614809994314762524676291987401229436578335826323455057677834704077394348050399183695819582102903201186634801131802566796223853236285575582772593481367223797554407613756897192443931713372642485761754803457401443776895455234070233166232740517005941879461855260675429566001560408037718982620214794424872976261972749084625110440169818451973273419790299602614281747104683818339604331541676945667875244822215412691936199552545629360225943912083272371432574843168585962013519403423033945774898424692577130808486224157480701443141591031043717741389369221729928084369857052395902911875445556061382073032379971747297396374733824612897268161529010252416185290773972248945969623940519497452526954159549966110419945929416606295962125893065218366353093286127789243494021435522276282619175188923253116023999360427396734131630406573453696248762945438424721925977889411501594740635476960987505820585142759027938901985311867589137922376737565097537201481463465342593404357380253075907752561899827663237819163252181063098485480835075693739598767443268199687635900037132116479931690221104910546974682695593127802480957166342986774931465847824195022848915146924848523484239996630587434671256777967979368318048634471262611101343063775159673288290835714902186028532478944192375721258114140864513)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece296_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece296_q852_oai
