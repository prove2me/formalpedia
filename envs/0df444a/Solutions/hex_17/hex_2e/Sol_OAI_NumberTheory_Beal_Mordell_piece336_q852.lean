-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece336_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:36:53.894571+00:00
-- url     : https://prove2.me/submissions/13891f98-849b-4596-985d-ec47526eed64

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
private theorem piece336_q852_oai : Chunk 11460287332 11462023400 :=
  certify 0xc38153c81bd62030ff140399c48fbb16a866e036171878f602f78e3c30253dab159d1ee2033820686dbbc7b104b043b036ece9582d5c48c67820794079d7dc94da0281d240da9a04a76d1690e9e8073d8689621faaf4bf0c0f74ad71cf420c86e0754ce0e0beae0457ab1404f688ded3d05391eb5fe206c819507b474f5c17feebf0883e8a1e2ebd4e9b860022bec7f30b4a57112b24082cbc5715f719d0de80aa0d51985fb1d75abc2cdd5c0097082e82fc5d87989ef2b825e7334403fc9012c034aae6faca281c6d7a981e720fb8f00872cb9939c22b2041d1fd2e2e48173d091e0e1139f40b450035a4ebe5d292127201a20b0b08af8cedc54a1cf03ff98ff0900de61accafbcdde3dfe6f37040995f79bbc7bfcde6e081897290f861071c4aaa2e1ad9d43a9a0bc4c2cba7e6c1c359ef806ae157deac7f69f6fd70152749270181d51b79f031f838471b4234166cd9a880c8f5e1048c1a981d09dd18b1d27196855f96d3c03411c060945566b9b409be68081747fc182c6234d86e3edb950a0804fd91da4820f93c703f8fb1f17515dbaadd7697c748095029cd002895b24fbf5e53eae8a052841c8baf9d6a93b03435cc1949324ff94a81ceeb00881a2edf6843282620c32c344db5c4f4cd1499abe9fdae028db46f40d77aef7189739a9806b0b372120969e67d8192244c4f94a65e8eb73bb9bd03b63815f3ab3b0929b0c163784dcffa5c9c81bb2308918fb83eabe87a50153f30264afd9000f9d2e863cc88dc41922876ad702300ee8234d375000aeffff5466e18b216bd05b347fcd03592daa69db77a2d06a3812bf2d72bd67a378f461cd035796331ed6c40e591b6581500cfb46ef5ca89d32c90012566018507feb66ce380e731577304858ce2a472c0a0e0b23bd183893d7e043a7c710d6d9446e9f5240b97791ef79812f137d8e07327e7c5f659fdfd9b140573643c02abcf8dcbd8e0375d86379f08cc771f1408614601ed192bee7a081a85d26f6d8cc40decc50380a8ee4c0c0ba64ae1801483283160a9005378ed93db6e60dd81dac75289c2c2ade5b0c0c6132b5b46cbb8c97e0500896dbfb882a05a4301704c55531e9e91678204d96b3c2cb840129bf03d310bc304137f75df810bf77fed88f690eec0699ac88fbdf8ad0c4de4807a120420c4edcfbbd0305b74119fee76608b19206211bcaf9ddcfc70bf015e4f7d5b3b4dac20e79204fcd656fc7d8a4bcbf032b356e186eaea4230d920130f38287462a49da31405a6dc668a18620a822b39e016fadddd91f03bae3f530c847484ce7d113c2e5c7b60603f45dc65c2c5ae3f083d5ba02e660a8f02e481a223ebe28f8872dc05a2a6a97185038259f8e07e859aabcc81db2eb18bfb8c30912fc391e380696e94451d5c6af5c1010d8475a919d36c9220502980b3e69ce22b06934f7819d861576d23698756580728860990e062f2ec0462b0c02390140ae6e281be05958862f62cbcba436418d6ecdc61e081a0de86b4e65236dc033ed0a951fad418c18602ccade85228167ff4217340d11c253d02c6d9a7c95a806447ea3e11b5c502f49b516c2ef999f7a021fc63ec74dc84f0ef2aff540cd1e21306d2e4da7674877ce8fd166d06bb1c0eb9d79f17459707df73a5484473689140ec4c84abf735d99c80ad27bd92e237ca00ec503d9eb0a5446d55c7976f10e780d736e23b2c0d3332e608bb06c7f98606fa4c0f36f0e7631c96456b665035716787496f8e0c359161c09948b512f1c265385b2d7036b20ebb1217b2a5d7da5082477c6c4375d96e514e3e0f1039d492585f91df42493e5fe3cad7cf5a96f340eee29cd64cb6965af46b47d16b55c7b73061dd6665c8c8a2189325b4230a30848db737c661693402263620a0d26468f37ac93109378ec0ccd175baa26c71e02153fbacc1d972be29907af754269b6c545fdd598ef8695a479f81ae024bedca9c81b1ed3cf8627ce24d90e86de81dfdcd013eabb00a0d6eb4f5f8f87537b8e19dd74cc66d29a881ba2c39a67f12e48d1031645225d7a3f61e603030181c0e02950b5bde85e81bbd8d311d5030177c0e0292a09019de903c9f642cd0301659d1d42b7ae09576eb674d0391d5460f77115c00a181a2de635366acdabde8ebd03a659d6eb0155a5d5c2dd06494eee5b9e1dc9f6074d100f24bb381fbed76a3a522437546f0665b7c900e227aedd175ce349e18180a40f4e558c0d4b0fa7d030c1be73d748550713033d45b10382e517ae0b05e86fd500e607e8ddb528369e6b4ff7e586f27865aa7218c34029df8c9ec3c9eece5aa6c49fcfb06550474cd00f5cc2d472b51ac003e3fffcb20cd4f529a2f4ba7c693408007c800767fffc7fff880002800008000480002 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                       exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 11460287332) (instOfNatNat (nat_lit 11460287332))) (@OfNat.ofNat Nat (nat_lit 11462023400) (instOfNatNat (nat_lit 11462023400))) (@OfNat.ofNat Nat (nat_lit 1186805125548804115944084387951841024909883413319306480393908215004344528114929962486386926343795255867321551678428916526354955263309397668490605806386725622008260948679193449495829873857370869681434991389081888603623389416742679926914096492135785712833865227655085729989700177914530418380802440632162435040211309023632399260261894142221923203408959492581012360683101504944251936408655402589675833274625741237573396736615437244577300522074316473982846158738614039249779784504826120745723557136074603060955612195727923766325077905876406456861840928750831209213933080657678406704962101212163026687683883005370960608826861023472280285366579103535676829911010544536944438849266660454753392708130317871678003111122300397314194135864449388389693243683490652080610842054278341509709314048898567798536964143462800197817375286012390641327239829737334512280586261587722902436130689772341130942744007844563625556003562228194671770078555814788371371022693238305384855386008991865097265244246877049616356074586399149135346339423345874762167297507533667831192557351152662276890493265212129777874930557740284669603496970309642489795234500913881699537570126901789538821371071084660855235432304021971978533600822572595249848506339582332256692400557069473919567505869740119846103583498365847893143671173623789989784136387128961632197484633524178486479230476524443124184618800213627533796615967119364002773686797918420077272167495318069375604610956316086868777827877942989868362664801106805644211669931629998707954741699675449844928463799586662342083633837232416380874641071441276146020925917606126844264635845862023399406186797873723064704350932138147996266935383373564326553106652800929336003909978033696734233205505317449080210270614010734745676670406154111644053455297892918687026045488555558057077765828900003482101053304646767724165764823374472823146346036176124130894792384653964945761492696420615992006321996677782184675316995169774078004598972644313083558525780768172725928795633683071071695398377275593303498841315461774411923200394911426087834183519392119126810610093771937003803957876253749457464908998469034768129591251290840172838229632801215899080580609673619086590176700912788085313904619547001916064024254411555223536960229859663989622794798413397294966614344705349758810193814596842267677801173059251599940414335471282852965180552027777510120846515225447795395923196309506801812450689250497481961385833588300493290330819684828008700298475059554568410931654171877327032189311657906889544817003572873994815935039819097719006776129717045491979068709430247163469581136568607600901133633190170861824166566277710979878813879910738060298303807083597292830227550104733625136119601225057661722018856078019329936548863033180237185839764056773761595588270382431189341277902086173220909159079551915764274973927266535476680937891568618409860869366785430585825616213310593262097265781442937790638987380696284693149399219493851805036056688745350248457070478395408052219940962157451455830065339733380394665802973282760401987685604074222926197702340851286748810847396222699776685623505260268732527592532201770131203331956722933419012022288099415495406097412053114494268159797930137044873251509346214189653744515747780398270719342771447563670022056572803189285316589254062491458289686220042468865983081807562046815413887429526487963312665409673474358941031909947411854501452677996044220172978531233715120635147437872682810146020914692729543563222438795698484528106228363448237730760612279858985986863230082041078398130833481535964741325497990581528426548852075243705507178874296686763735868103350666603877009731948003134010341259184593744428469205148972540481566645395126771166042794582913116288255714807075687555519352892870999160940088409034265379323339005266136590332572205021358204681110620908613265371045658131309518374290393347682628657491492884033783451626879295528521664438460646461409667540785766566706289308331911179947482812879127112463445201968271907458378892123865362397439781626389711173972809207089443501118067909218601261173510386219283854984538501121253935931574511996827082103013361299488770) (instOfNatNat (nat_lit 1186805125548804115944084387951841024909883413319306480393908215004344528114929962486386926343795255867321551678428916526354955263309397668490605806386725622008260948679193449495829873857370869681434991389081888603623389416742679926914096492135785712833865227655085729989700177914530418380802440632162435040211309023632399260261894142221923203408959492581012360683101504944251936408655402589675833274625741237573396736615437244577300522074316473982846158738614039249779784504826120745723557136074603060955612195727923766325077905876406456861840928750831209213933080657678406704962101212163026687683883005370960608826861023472280285366579103535676829911010544536944438849266660454753392708130317871678003111122300397314194135864449388389693243683490652080610842054278341509709314048898567798536964143462800197817375286012390641327239829737334512280586261587722902436130689772341130942744007844563625556003562228194671770078555814788371371022693238305384855386008991865097265244246877049616356074586399149135346339423345874762167297507533667831192557351152662276890493265212129777874930557740284669603496970309642489795234500913881699537570126901789538821371071084660855235432304021971978533600822572595249848506339582332256692400557069473919567505869740119846103583498365847893143671173623789989784136387128961632197484633524178486479230476524443124184618800213627533796615967119364002773686797918420077272167495318069375604610956316086868777827877942989868362664801106805644211669931629998707954741699675449844928463799586662342083633837232416380874641071441276146020925917606126844264635845862023399406186797873723064704350932138147996266935383373564326553106652800929336003909978033696734233205505317449080210270614010734745676670406154111644053455297892918687026045488555558057077765828900003482101053304646767724165764823374472823146346036176124130894792384653964945761492696420615992006321996677782184675316995169774078004598972644313083558525780768172725928795633683071071695398377275593303498841315461774411923200394911426087834183519392119126810610093771937003803957876253749457464908998469034768129591251290840172838229632801215899080580609673619086590176700912788085313904619547001916064024254411555223536960229859663989622794798413397294966614344705349758810193814596842267677801173059251599940414335471282852965180552027777510120846515225447795395923196309506801812450689250497481961385833588300493290330819684828008700298475059554568410931654171877327032189311657906889544817003572873994815935039819097719006776129717045491979068709430247163469581136568607600901133633190170861824166566277710979878813879910738060298303807083597292830227550104733625136119601225057661722018856078019329936548863033180237185839764056773761595588270382431189341277902086173220909159079551915764274973927266535476680937891568618409860869366785430585825616213310593262097265781442937790638987380696284693149399219493851805036056688745350248457070478395408052219940962157451455830065339733380394665802973282760401987685604074222926197702340851286748810847396222699776685623505260268732527592532201770131203331956722933419012022288099415495406097412053114494268159797930137044873251509346214189653744515747780398270719342771447563670022056572803189285316589254062491458289686220042468865983081807562046815413887429526487963312665409673474358941031909947411854501452677996044220172978531233715120635147437872682810146020914692729543563222438795698484528106228363448237730760612279858985986863230082041078398130833481535964741325497990581528426548852075243705507178874296686763735868103350666603877009731948003134010341259184593744428469205148972540481566645395126771166042794582913116288255714807075687555519352892870999160940088409034265379323339005266136590332572205021358204681110620908613265371045658131309518374290393347682628657491492884033783451626879295528521664438460646461409667540785766566706289308331911179947482812879127112463445201968271907458378892123865362397439781626389711173972809207089443501118067909218601261173510386219283854984538501121253935931574511996827082103013361299488770)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece336_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece336_q852_oai
