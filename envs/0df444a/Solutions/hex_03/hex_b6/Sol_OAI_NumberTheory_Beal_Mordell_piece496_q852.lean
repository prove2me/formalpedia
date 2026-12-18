-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece496_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:42:25.658647+00:00
-- url     : https://prove2.me/submissions/97d013b8-d656-480d-85a1-2388cc23c772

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
private theorem piece496_q852_oai : Chunk 22705644368 22712851384 :=
  certify 0x3b59fc3e4366313c3c3c901192e5a2e41b478fdf8078472b8e42dafa6fe8b09d5034a8a8c03bb8b1db761ea2c482ed9980e5aef2c0c5351f2ef52e5d92d2941c2673471ea8584b03137b6c2c73c4e5b8189bdb61639e272dc0320b7413ede52557a31960044cc1ab0a8a2ed8c18de6273dee7d9998a0179cfe520dca2dd202199dec5edd84a4196060faeb540bba6ea5304024a92970f6745624599ee96c81affdc1384ac424dbd3795546c82dc0a03a1ea681fe8e863dca5ab0d0a9cc972e607e41af1e380d38370afb69ad800087fffe8003f7fffe8818448b46e1a3b96081a80b990b943338168f72c04b74874616dde09afee481b0cdc2d161bd30c150c901a9561947a1f1b0ecc638040fa8623eb61c102d2c903f7113485a5ee4f2a3638160ec25555f7276b7b0c0b2e1f0dfb0788fe49860689b675927769c8b671403fb21323cdc54f6e0530b377fe8dfc148db140756f693697a309117e072745bce21f9eebb57140f69486aaa3b6f10af860608e5125a238008c47140d31538f699b531ed7e00f696fbde7bcf68bb015c28c2f7d76b8697a0495b999434fb010d5cc700bda95b4149135772063c097ef80b39cccb040b2e8ad8525b1028de800cc283ca26edc1661fc9036d6f7d16feac5f77a01c0ef28269fe8fce931402b2a929313ddf660462e326572c44215bf00b37862539f57f02d56ae1aa04b1f525a85e156ae3eb02c2c70abd2ec9eb8601bd52bc4612f72129d7cb00c31684a15c93f1dd7c7838d047792b40a7a20cd00beec24a34351e5611750daa06817bcb32d52b3dc9df9d128425030b086e680416e6844ab728816fc0d2b6b048ee036df760695b58247701b6fbb018181ccbdb2e01baab81872e90d38e663523199606074629d64450773ab1400971ea60ed2e805704e1e7ae078836c20c9dc6c3f3250b830f4c047715364818741ccaa029b5cf84ad2cb0e70f63e6648095f158358a40a55efc03726d2e70d19dd29ec0668159b2768a2a64b0ecb67cc9b5d3ebc89d0d9206ae73b12cc94aecbfd63774b2eee0f4fd8a01d5599186885ecae4031b8fdf96152b3b27096cea81cc0b00ce44470adb93f443619f4f77501cfee68188acc592aa9b38003f7fffd8003f7fffd3968c5fcc283589cac3a6800a4ee0b2e8993bdc4552c0513955b506a4068ddb09602da534a252dbd3e890b2401147664e3eef9fe75724818b9d92c35e2ff65e74501f45e7d62c086933de181230786123d0429b4c1c903a9cf3fba8b3ead68499206a6da9a3b1f82ee9f8c7012f775aa90f3fcfeb8206c8f6fa8d828bfdb75140c1b9549037c4804a708e0505c0115dcc8897e0b47004c2e9c0d7930d81aa1818e62e1ff48d6ac8f5c5038fef125a9f2ca3b298a018e60657182538d2f40c28d6f0033154db6f8601654b51e54a3bdaaf40112d70e571d674777e044fb69eb8f3ca274f447037f9107337161ac72062d51dd43ba840f6f94703206dd255aa2b64bdf801160f77dab52556a8a72c0d75868194ec147507e0121f4c912174f0def40991f09972cddd811e818c852bc9f992dc97b749038d36aeaed9d2d773ae380268a7f64766d5ab90075251aafe185fc4458a0112c75e07249edb49c300b8e340adc64aee72000d5214117b042cabf00a234a910330c6651ae3801cf277a77a3104dbc3e2ea1060cbd78a1bb46680c22c8cb6f2a08946c100ea735edf5b683d8ced675eb81cf3034ee4394c4dbfed037fe2c29666f464ca680898fbf18b3443a1892beb4c0ff72732528d4ed6ddedec1f287cbcd5bc93c7009f241804596438cd14067aa06e7873b95d23aef806efe79f91695feb08a07bf48e66503a3a73b03db218c3992a5a02a62d869fd0d4e91dae2b5f537db5ea3b92e7f4e246beb43fdf6880f4191d6edeaabb8003f800027ffff7fff980002800008000780005 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                     exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 22705644368) (instOfNatNat (nat_lit 22705644368))) (@OfNat.ofNat Nat (nat_lit 22712851384) (instOfNatNat (nat_lit 22712851384))) (@OfNat.ofNat Nat (nat_lit 59916126482760510476426784041679723204273988181278952778456477240979862540881088533130995050632537435771095336902278010663099694595386652467986115850882990203004538165611795929679687486648526592608171514772116365416326997902328548900302953574172811887711411090253972092193459605777203571780138383690063334423244867291212412110761361069996155590303116706789525139245551510068965818942440274383468481120670818663724901797320019308125998064711179967470575877834466089779316295545029252181768183174379580271167903933726948072254083736280972714793773006599231895317473699579545732805809668022662585052302527445843407272171076217179909497482077095550585681209298645522143036468998717650043708458845231956995838310125148213475314208125163672417470964717931905920669735726939222398987998062057184427368139538353003001755200999935037104155156394860200790663836027721342612918155595959785317564699864279409273954061272059522599597692943556944359764314591739984972150241560581546707038595106774916390553246511103232120417661825779751664811878152215554408306405568385120454846207126333987096105232774974798867618664003528626147068532511235205609843778837398926124067234610987691711421899968909069570642232146792388600809371437756737903531523271803669092474285432886319060450162962422107737088424636862147924329765676446029082937125026075815044488377792220341484631686272567743116318897587889322472425076116680430850540719109278279105076024124453285859987201858324594974691163968697762457861739709982652738623121296285208214235658688197107861981455251215642595877089288577200894677371099730861876744210610682921611820275963128385940111593426751603099786974173297002148429542407442282519364827048167963368766324748178820366981034171002659712876434870361756182026724594181858814554205571228251171418026093497398386409794036730509580546817711446948889244856414612773127629583340955474225633838378522114399628079732079737246262508978853068921229193270003943412340772999785173930226787195095787204807470684427854355701702357090470334534657625149466412121789927144489653251629564782971239622835414443791223037931964381117741293628212098696937820453710403596989776553742833238490642799865494723080719696104909413940864391943227049891113443788361723594825429805434923599375528254267267549780644309705293065488544579163821411550228265345460891867219883178099021708075459686713563915650346976032455965602436732991889848088083670136723402118911338095604255021335016743559882572772189237806600966756650470779135490372316306650494630408790360999355897002498551085086683288958276236499721858745781448086017022634080943654934602704289284786099118433213086749076999823731905792361734575914511396891632174112811681970185666314241443606382074240051199824094869024518754612349408687374545305298227251056192058872603548614672656391547322832690565122901136000158832861020764622465259920673677945328754576801103466204805737259519300465396231742187291955824568882853184002590351128499123424536302964180535181170399943676826698135033754305859347800673432259847001797645078098009498979226044295670066326151173366242864833347753054084194798214568064106476081758498723232908713347780555494186040962857251231773680627218811719582322597861232835057724778065607648522871502126483622658108951538012603865302181421609640200917455273972621213458251605609261537293753434987652710405) (instOfNatNat (nat_lit 59916126482760510476426784041679723204273988181278952778456477240979862540881088533130995050632537435771095336902278010663099694595386652467986115850882990203004538165611795929679687486648526592608171514772116365416326997902328548900302953574172811887711411090253972092193459605777203571780138383690063334423244867291212412110761361069996155590303116706789525139245551510068965818942440274383468481120670818663724901797320019308125998064711179967470575877834466089779316295545029252181768183174379580271167903933726948072254083736280972714793773006599231895317473699579545732805809668022662585052302527445843407272171076217179909497482077095550585681209298645522143036468998717650043708458845231956995838310125148213475314208125163672417470964717931905920669735726939222398987998062057184427368139538353003001755200999935037104155156394860200790663836027721342612918155595959785317564699864279409273954061272059522599597692943556944359764314591739984972150241560581546707038595106774916390553246511103232120417661825779751664811878152215554408306405568385120454846207126333987096105232774974798867618664003528626147068532511235205609843778837398926124067234610987691711421899968909069570642232146792388600809371437756737903531523271803669092474285432886319060450162962422107737088424636862147924329765676446029082937125026075815044488377792220341484631686272567743116318897587889322472425076116680430850540719109278279105076024124453285859987201858324594974691163968697762457861739709982652738623121296285208214235658688197107861981455251215642595877089288577200894677371099730861876744210610682921611820275963128385940111593426751603099786974173297002148429542407442282519364827048167963368766324748178820366981034171002659712876434870361756182026724594181858814554205571228251171418026093497398386409794036730509580546817711446948889244856414612773127629583340955474225633838378522114399628079732079737246262508978853068921229193270003943412340772999785173930226787195095787204807470684427854355701702357090470334534657625149466412121789927144489653251629564782971239622835414443791223037931964381117741293628212098696937820453710403596989776553742833238490642799865494723080719696104909413940864391943227049891113443788361723594825429805434923599375528254267267549780644309705293065488544579163821411550228265345460891867219883178099021708075459686713563915650346976032455965602436732991889848088083670136723402118911338095604255021335016743559882572772189237806600966756650470779135490372316306650494630408790360999355897002498551085086683288958276236499721858745781448086017022634080943654934602704289284786099118433213086749076999823731905792361734575914511396891632174112811681970185666314241443606382074240051199824094869024518754612349408687374545305298227251056192058872603548614672656391547322832690565122901136000158832861020764622465259920673677945328754576801103466204805737259519300465396231742187291955824568882853184002590351128499123424536302964180535181170399943676826698135033754305859347800673432259847001797645078098009498979226044295670066326151173366242864833347753054084194798214568064106476081758498723232908713347780555494186040962857251231773680627218811719582322597861232835057724778065607648522871502126483622658108951538012603865302181421609640200917455273972621213458251605609261537293753434987652710405)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece496_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece496_q852_oai
