-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece594_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:45:57.810579+00:00
-- url     : https://prove2.me/submissions/753b55ec-de1e-46a3-9ed8-f5e3ddb8430c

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
private theorem piece594_q852_oai : Chunk 30368024856 30382445080 :=
  certify 0x633339825219de1bdae381118d47ab37992731ed1c0e4bb6d3cb88d775860816fe6e11337f4ec78ec501823e606f58c7115378a004cae361801c78c93b14002344e32de8fbcd0e081b6a2147daa95ee394100f4e6bc7730b9fee96181439a8851b3d0a2b2fc07e99b01e47065274bd696030aaf3c0c6f1838cbf007e35bfa9d83f101016381964ab2372e311fc070c02b59ca4f35c3231760005d18b2e0e4c051ec7240912164e36faf1ae4a98e02accf6dbe1d9421bb008efc09a4c452e5da959200ff39ac469f3b0ebd3c703f70374ad7d662a7201206d57539f09abd4bc70371313a69ca8999720629e2838ebc72f9a4b1409d85e19bd5c215a80783d0b99ab093e2e511c0314993c023f07f661a281bd2c20a4844e8adc0c82160a160449e69286002fe088e82d4ce15ec3039822515ea50f3d15f804dd08488f2d23d9b3c10ef5903f4e6d56a246c31b7a17614893a05c71c14100bee4a050d483a2bdf3ea780773ade8a41ee9b9a54500334d480472c45632848293b204a848bbcf3034ed3f8002a8000480034800040091560ccc1d12ad7059600067ca1e37705c8be212406875a6364c0284761d8e05edbddd97e20b9cd57140c0f033a3a0a85c36222806fc995c198e618db70c0a9a59e63d1f4c3be7e0328fe2dc4196b6f79f7cb01e3daa734b8f89e30463807caf5246a21490723d32c0d00c76d06c34f9d76006f4be6ffd70752c65f2401b7f2b49ae04861aba28006f28d62e88af740c102360133dc2eb5781001260c3f76a4807f4c4d02359116cf0d662e2e820743fbc3c3075601250c700935dbbe563b2545982060a93081fb6698663c3034ac203a51136db0df806923ebd1899c51497ab2c04b43879213e845a704ae50e709a4e7d438c503de55e4988a0e4737a04001a40001c0019c0001127f82847619bbacbb37340a3273db54fbdf9058ba481941fffda7b6f46dc0c188f7194006181ddc6480e1940bdc940132dc055ef00ccfd18ea866081adbd0910b0851d16c100510de4746af9c6a03119a012319090512b0dc55040c03a6310e54ae4d70fe481f8a74a99eed1907bd004a6a070676cf557201ea79a5f3792ce9433fdb440129a81c19db3d55c7a699f11f342da093f5db2c0cbeb63c283cb7d45e80a0c03a6a46f27a848da727f6839bddd479919368cd01681e60dbfff4d61d805d90ee898b9d0f7d4f4d939dd00d80b01625b076571f9ee644ebd8cdd4b75e99d440ab04699b81215d9c0019c0000c00194000099ed0c8db516f3aa98613405da64daf1768bf65e818f817458e804a2c9d71c09dcda701bdf710b053648076e8ddf3093b08d25f32c07c2ad9b1ad74bc010ae48131c3593772c5667e3f1c08003180022800088000080003800018000980007 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                   exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 30368024856) (instOfNatNat (nat_lit 30368024856))) (@OfNat.ofNat Nat (nat_lit 30382445080) (instOfNatNat (nat_lit 30382445080))) (@OfNat.ofNat Nat (nat_lit 67334469082311298241989944942763868126742180674400527469600953739684072318589451441444241471174104068915563172202004847072800528751949060275155103072454118503174645675170104420636367867852456024230891994304311189783005513368834876943367650492716092789054891819822827919497999547664929842188613979140618301707543008005533366683844256089539527325337855263155236917845189880747495936012857955045375484274136986137598307234039847684540441842426298582556153874350199980705499804419504003681927091863262704744997768950491382667266310986230134193841835557489090361859367775412421713776353864315169779423855245552351988057289562987196163620413511820324296769466664241909099917974482588712215266751004015551975074873437237115104162674935713752860285868611432095379823892788070097736775037570711018501318883069855013105506289603968912340709596204272334632026308344684126498766875297686325441919974380635431602373937412231684575652059989248899841026551874799422376212868325717194534071120562388407852626694125977504050074647014221081107300112109208158448082519477536832887572696205861980102872846272072018690182708949089653601031923934411657650212201961661734991279705493129028911692221857676232529524900765115118391076638165774810301556377854263636188599150118124334892245709242736435345263513263314343398901724716692154003720677017656138559092559958221120634824816128304565776773016327631556003701889575701383400586499409012751806055316160366362843067994034194023538723566452114079583157530230505801958551734137753535070664362048178758154745763657902402016389736132460200816991656170953625393893639726429635620140010674132130446117659356574117711129423371652078737127896744192310076732942489516803364368744263595695078755516216963191750586826162730391921958514771767332998673068930368694528860364846173848648927604327401397609796677206359649906427677099989613307478118120204046327788478995336122415433977434431078901558368768839891524112053596636130044224507206948131526538127357542955320696096386757722012823505464648921141226289892552152327324125693075326640563031485647646352727633309543984937342449568680113217437403913405873169160160217318554685122639932600809040173293701980304154279049502246263610049233815778669796390678617941540579284637524150185552031625644491619873085253322280612604311124468718457240016836183209950076448898507770773893277060981395090115023507167303441772577788086614259904667899085193223) (instOfNatNat (nat_lit 67334469082311298241989944942763868126742180674400527469600953739684072318589451441444241471174104068915563172202004847072800528751949060275155103072454118503174645675170104420636367867852456024230891994304311189783005513368834876943367650492716092789054891819822827919497999547664929842188613979140618301707543008005533366683844256089539527325337855263155236917845189880747495936012857955045375484274136986137598307234039847684540441842426298582556153874350199980705499804419504003681927091863262704744997768950491382667266310986230134193841835557489090361859367775412421713776353864315169779423855245552351988057289562987196163620413511820324296769466664241909099917974482588712215266751004015551975074873437237115104162674935713752860285868611432095379823892788070097736775037570711018501318883069855013105506289603968912340709596204272334632026308344684126498766875297686325441919974380635431602373937412231684575652059989248899841026551874799422376212868325717194534071120562388407852626694125977504050074647014221081107300112109208158448082519477536832887572696205861980102872846272072018690182708949089653601031923934411657650212201961661734991279705493129028911692221857676232529524900765115118391076638165774810301556377854263636188599150118124334892245709242736435345263513263314343398901724716692154003720677017656138559092559958221120634824816128304565776773016327631556003701889575701383400586499409012751806055316160366362843067994034194023538723566452114079583157530230505801958551734137753535070664362048178758154745763657902402016389736132460200816991656170953625393893639726429635620140010674132130446117659356574117711129423371652078737127896744192310076732942489516803364368744263595695078755516216963191750586826162730391921958514771767332998673068930368694528860364846173848648927604327401397609796677206359649906427677099989613307478118120204046327788478995336122415433977434431078901558368768839891524112053596636130044224507206948131526538127357542955320696096386757722012823505464648921141226289892552152327324125693075326640563031485647646352727633309543984937342449568680113217437403913405873169160160217318554685122639932600809040173293701980304154279049502246263610049233815778669796390678617941540579284637524150185552031625644491619873085253322280612604311124468718457240016836183209950076448898507770773893277060981395090115023507167303441772577788086614259904667899085193223)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece594_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece594_q852_oai
