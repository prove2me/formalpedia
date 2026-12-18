-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece806_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:53:24.429721+00:00
-- url     : https://prove2.me/submissions/5ec8e682-3e03-4721-bbd7-dcb24b57584d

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
private theorem piece806_q852_oai : Chunk 57925969220 58020300000 :=
  certify 0x1cc064cb6bb8f86d12d248027be644f1b4674dfc932c0800308001dee8e8557eb162b656a648076da2a17a4ffa498e834d00ee6fc32bf44742db0f9202d9c71493c7b92f2294700be14d77464420d1caf92028302000c20006c9039baf83c9c3e7d79a581406e144c69ffe47130c080030800193e87f763e330cd3078601b41f04e51ca7b0469f24005c9906667ef1d5d986001329c528df5954bb02000be0005c21b462a15aa9bda6e2658168e321671836bcaec02741e2d4e3dada7f7e0400174000a9f9b236266ba50b23ab24024bd05ccc0dd535a1ef9601f62f95286458b9e341cb00ece912144eec6f620e3813f497d1e68457bebd02000b2000485a1b85a183350267e1801ba584cd89027725ac501bf252b4ea7b33481f8100055000206626b27b04ee430bc532c0e5195472aa9e48753628030fd1bfafb360f7cb0c031557996f0ba69f06080f8c7d54e5808caa348c900d18a025572076e05f81000510001d960ff14119cab0113212c01f349afe3700c976808e04001340006669a1dd86ea166a8ba3cb00a459ba24f15421db2aa5807a43b79d9186d6b900b02421a332cac5d1e180adce61d845ab5b6e9d32c03b4a2f58a0b2569c810004900015db1a89eb3ab9c192aac900198a9e3d1f546090e181cef4097e6c05c1a2e564d018fcd3c581b9acb1d81000450000eb6f326bf7b119d0759c9039b159b2b448af4f872380f1306e0ee27d5dfadc501a6cf2bd5bdc6e0d0a1815422fe05c2cb16e8c1007842a61e6d97f9c182017d92221332358c42b8cb020008200017c68aec6b62063fb713920031b00834fd778869a12400801305fb7242aba4a2810003d0000658dacd69f5039383698cd018181e67f4b1840cedaa00c5009281e733896a37c4b59201abc0aa63251ff13cf1408001c80001ec2311f3c8970d7908601b8ed13dc446d32dfc30200069ffffcc1ed845918f4a7cf2da5801d0625cc9b7f2e57acc9004e6bd21c6e968fc82a3800d7f6c6c8d44f8beb0c0db52860e510fa9f9a28e001c71f06c7c5ab6a704020d5f5f6c838ac2193648100030ffff99a5aa6dd58080cd4c9b2c04feea81d7aefe7e4786018800c99d0fde48c1040800167fffa179ad9b5df9ffa6ce0802b58b23cac2f221730c02f7f8f14ca5bd52a7b64800b3230694acde52ec0800147fff830adb64619b8d3abb5648121372e7fdc43c4dc0800127fff63f514a42e51c968942280253eaf4b5117dc2ec0800117fff41fd13a5975c752633464814893c891ee7d2a8c10c08001080002800147fffe8000c8000a800108000e (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                   exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 57925969220) (instOfNatNat (nat_lit 57925969220))) (@OfNat.ofNat Nat (nat_lit 58020300000) (instOfNatNat (nat_lit 58020300000))) (@OfNat.ofNat Nat (nat_lit 1455555092004174279085620298991137228762900667863650771575998675111915177298354663470987684963415984865027120112317522242866285145911177527015148780707684484531457768549153484817283422657001138374536435861693669978097970188366998679819285163678422541458212847864151563022865873138630724966952194592735491050759560284435991399250955625815464827827348890688672844449055731351447861148467544648979397718397269922732754965306357441188897378655286062039007867260756878985079355464730677916689568981107676672889965767674534468252544396998110243129674608620914152949233672370083553716558555039842128255391154236900457910586463013374307629935136356847073223553745141370748337365827586909168670005939082938087931611046121986195988976272628567135202639271338248846259555351368608947237050108677076194652975344223420876445979913078200535398433287162172574676888989337942128594518876875234423296742579892618585122477828792215573138239528239667653695101764302564774776481655386292474584429157262172273054146743633885943379652364096629751303857335632694109164319315676566552344620522713849563036861612415694894314188851452959927280587565849628484273568176022827438591531392665246782179963446720460066939245001315745144828748425236492642865055110680720690951349141159847932528405809840354494653083288843170527151806881946649908217238261107131328234430104345302602424572124659691841223936410554307516081862597927642462761134670798490496312318550226653252749579884836590038964676488774684854824527754340133546827136108774094004200363751882308646656346339085321291455794718165761061332039717736034219684024496368495023698024954914594284930867971504318328910398828473819994422452296412686432578150581344217970704742715786854913389750283928738284788508981479220077593298544013429311343358644888944044009674140156409753921910396717944821258048298942426079407019805945107526111407889927409642113961681133248053192182737339085101266209696578249498995332696509782560745477212091113196197530761552578988891532478631152773904021226204376788874196983265980321395683793191766164950472606575977709581215090051299187811844898042244032155029685681111266763129131506984211047814968630156220171302104589067824729961259579264117467633336226597460396741468541888488256166470369158508314638) (instOfNatNat (nat_lit 1455555092004174279085620298991137228762900667863650771575998675111915177298354663470987684963415984865027120112317522242866285145911177527015148780707684484531457768549153484817283422657001138374536435861693669978097970188366998679819285163678422541458212847864151563022865873138630724966952194592735491050759560284435991399250955625815464827827348890688672844449055731351447861148467544648979397718397269922732754965306357441188897378655286062039007867260756878985079355464730677916689568981107676672889965767674534468252544396998110243129674608620914152949233672370083553716558555039842128255391154236900457910586463013374307629935136356847073223553745141370748337365827586909168670005939082938087931611046121986195988976272628567135202639271338248846259555351368608947237050108677076194652975344223420876445979913078200535398433287162172574676888989337942128594518876875234423296742579892618585122477828792215573138239528239667653695101764302564774776481655386292474584429157262172273054146743633885943379652364096629751303857335632694109164319315676566552344620522713849563036861612415694894314188851452959927280587565849628484273568176022827438591531392665246782179963446720460066939245001315745144828748425236492642865055110680720690951349141159847932528405809840354494653083288843170527151806881946649908217238261107131328234430104345302602424572124659691841223936410554307516081862597927642462761134670798490496312318550226653252749579884836590038964676488774684854824527754340133546827136108774094004200363751882308646656346339085321291455794718165761061332039717736034219684024496368495023698024954914594284930867971504318328910398828473819994422452296412686432578150581344217970704742715786854913389750283928738284788508981479220077593298544013429311343358644888944044009674140156409753921910396717944821258048298942426079407019805945107526111407889927409642113961681133248053192182737339085101266209696578249498995332696509782560745477212091113196197530761552578988891532478631152773904021226204376788874196983265980321395683793191766164950472606575977709581215090051299187811844898042244032155029685681111266763129131506984211047814968630156220171302104589067824729961259579264117467633336226597460396741468541888488256166470369158508314638)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece806_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece806_q852_oai
