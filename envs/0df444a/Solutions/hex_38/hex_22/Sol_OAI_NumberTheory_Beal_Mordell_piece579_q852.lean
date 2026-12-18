-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece579_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:45:16.414555+00:00
-- url     : https://prove2.me/submissions/c3fcc5c9-a2ba-4732-b651-d69bd5a4ecbb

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
private theorem piece579_q852_oai : Chunk 27224853168 27239616808 :=
  certify 0x1587ecd93b61a439bb62808fb74752ee13df68f0c031f14e4f51952516d8604001d400106012f408b297be3cd024b03981a2558f1abf065f809e52387a1f5affbe6ac9029b162fd7977305332180d9d7a3ac735a305fe11c00bfa93796d47d923b98e00bde688ce6699ad8131405d069e0be4f699e5086018e808b73447582de43035c166ab930d039e8618077f237422b174cb902ef50213754802e8c8201b8d9ddd4e74616f1040192c9f8289b6420ae080a0c033e23c074f903341e81000a10003a883a43c5e7733a8acc5023618db94d44e831f7d92040027c000dbda0c35f558d71222af934012cfe6fab95acaf9672480ae1bf49a9925be0d3449022df30b0ce443aa20a63806ca5d442d599d7c6a450056297b9a6e03aec4a638070334014faa34f0ab0c0c2d2303a50c7a9d308606c73951ec5597e4a50400d4ab27684e77adc81c2ad19a6ae870943d034120ba23f3ed599095e580701c55ed22ca5bfe891c05a5d381e8b4d3e0760283014181d4ddfef0e3ae115fa4500deb126688bd259810009d00031ebf552ce9f978dea97c900a51e45aa1096f5437e380a5c6b24ee866a62040c901246f0fb3640e2dd5ca38047a99e545a2f26bbf45006c2f50acf8b363bb8204f0fb73cf036c4eef40223bf9d32fc9dae5e81352a2b15b0ec4a3afc03d376ea66fe22f850eb5fbec800ba0bb1291cd1a38f6001320005b79e6761491ce0810762581a49b5712be3a331290c020b64d722c8037f1e81b178fcf85eabf836c100f676b25b49ef62aada89a02c04ac62c8ec56f43f020012a0004cd21c5b5d0bae4a7081e5812e868436ff32a9813f1c0511f8948b4290e675a2806611e9315401272704501931b81d7fd7287098201a128d43772c918ac9db34051b112190cdf692de9648010244d974797a45477ff4f5c045ec0c557b4e7da7c1a0cab8bac9205df3332c03135b1f0ad4cbd5c803cb993d3a778907d1cead4590086751fe310745db7800307d3a58a5a9900b1c0336850170d6c774900696047a3d290c5d2cb2de00122000425744f72cbde7d9aaa72581bb5deeefe37e9d8604500bc2a6060e93c057103e580e6202b811ea6c0377fc9009747035c94dbad2988a040875f2b193dc9c889140603408541a3a1ae2b78e00b48d9aff07dde949c300597c9c7bba9a8d2c82019df8f886c04f9d110403d614581c9311b4ae0806c25a4b500de38f6fc0c56b638cae690e076007001c483661b842c91407365b4db2b645c6e063254e8b27f1462cb68cb009ff306971f6264abe1807ed7ac19e00b3f385f685b36c0ab9345b8338411a7a107c4be70e3666053f1c02d7e3478642e985b4703cea80ac45dddafac8acb78004680015800118000880007800058000880006 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                           exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 27224853168) (instOfNatNat (nat_lit 27224853168))) (@OfNat.ofNat Nat (nat_lit 27239616808) (instOfNatNat (nat_lit 27239616808))) (@OfNat.ofNat Nat (nat_lit 3402740533793398937026435412462320223677599558762019984288521725475627079324466363334845678626724459630264786556250548929981946696799801099757986125990816730171461960638260209536454863250635375338569250126779023493929408355881611641068143840593957461685666235667673918680246301730185627199244501817051072752618513436583602704330509069180502740848151665172452844592768776954139014044916064446126236376435582367889007748165464042616815002991573285761278259673185715391848553872095922132693297702098708387820979415679236959746905322420217807091015815695644911277603533304134767059893593376373309370362315569853620422508408166375418893402862563797089203607019805436863921440082050016986371006302130490584589015096458243517015868321389003736517244982545439113717104626294258694956379810746829480550130469805065482401726244867950542265742001196196119752711567568903638257976122511739262781238926343909060307530744269586947101294545884816567600381689937144913310160914929376239203107658110346127040098355673513524119217764791524192457764540184878749569256113437771617655427453436552023307626707146021771974054735550333716892884732113511623770743997897782941462003342653147321636181755154211012194278614613937318516766045379797514046372440916051563843729274759591433036005840418383599921408847434043346178571368188315805300638935270209848782765342587549158507431629607662016891567686262181739242425745441822841576778305992961490791151936800675549012374824071771346285907861953103948618211207430281393712945824519989779628498992976333071674027588298844344098980129032941617015302182232082160887132389902766165334680264719900058244872115723300848788489479498473646095811453984126246057999606272571086302504476593454200908382938209131677666572216737540262110388187178559940345249212435315079465614995184857020378590170039836076109692860046093559210273116561597706086104353618088277417883632224986129858772796765038749658390057056636601407064863524807531060664242062759392974332774197133200031423212902955427130045701249356369775527724218693312427222702230896389857319206094829880472394057883683519961883359614837465508479064893502763046463825228627443696074472631260289332799740862156061084246853493774742492406190238797649810653108849436515501012391258679918113740644108435781488584398648359044024987324357797985835471163833902728556777028163570077756541460970020320915918949959049506785592331090975225544710) (instOfNatNat (nat_lit 3402740533793398937026435412462320223677599558762019984288521725475627079324466363334845678626724459630264786556250548929981946696799801099757986125990816730171461960638260209536454863250635375338569250126779023493929408355881611641068143840593957461685666235667673918680246301730185627199244501817051072752618513436583602704330509069180502740848151665172452844592768776954139014044916064446126236376435582367889007748165464042616815002991573285761278259673185715391848553872095922132693297702098708387820979415679236959746905322420217807091015815695644911277603533304134767059893593376373309370362315569853620422508408166375418893402862563797089203607019805436863921440082050016986371006302130490584589015096458243517015868321389003736517244982545439113717104626294258694956379810746829480550130469805065482401726244867950542265742001196196119752711567568903638257976122511739262781238926343909060307530744269586947101294545884816567600381689937144913310160914929376239203107658110346127040098355673513524119217764791524192457764540184878749569256113437771617655427453436552023307626707146021771974054735550333716892884732113511623770743997897782941462003342653147321636181755154211012194278614613937318516766045379797514046372440916051563843729274759591433036005840418383599921408847434043346178571368188315805300638935270209848782765342587549158507431629607662016891567686262181739242425745441822841576778305992961490791151936800675549012374824071771346285907861953103948618211207430281393712945824519989779628498992976333071674027588298844344098980129032941617015302182232082160887132389902766165334680264719900058244872115723300848788489479498473646095811453984126246057999606272571086302504476593454200908382938209131677666572216737540262110388187178559940345249212435315079465614995184857020378590170039836076109692860046093559210273116561597706086104353618088277417883632224986129858772796765038749658390057056636601407064863524807531060664242062759392974332774197133200031423212902955427130045701249356369775527724218693312427222702230896389857319206094829880472394057883683519961883359614837465508479064893502763046463825228627443696074472631260289332799740862156061084246853493774742492406190238797649810653108849436515501012391258679918113740644108435781488584398648359044024987324357797985835471163833902728556777028163570077756541460970020320915918949959049506785592331090975225544710)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece579_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece579_q852_oai
