-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece529_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:43:49.87218+00:00
-- url     : https://prove2.me/submissions/7f720833-e8c1-43ed-b6af-73a6ccea72c6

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
private theorem piece529_q852_oai : Chunk 23165667924 23170949436 :=
  certify 0x3000150000ddcc006ff7a24ef7c4452c0d85462c29c3bb079388e0413be36cdcbafd19f7c702aa112b1fb6c7e144aa9201c09b5faee376e79ceccb00bdb9c1c0d5af541542381dd14fe9e601a09c1e31c02bbbc3e6c9e2886f7e01735d82afd7eaab700c1fbd4e5e7a25d8d48a0161901c20a25b5d8ac3013fd80197d4a0436733d9a011f8a2ad01179515bf0035f53d5e14b0ec69f81581632d2e3f9178bd00a9cbffbb0ae4aeb4be381d3dca27ed494bc053e5793019d7e9ceac8e01504081c25c42bf2f4090a5249fde44fad16e28015c93f2ab5fcdcc2e16d4d5c0747ee5a2427d91775f9ae2a8496f2fe726e6bd340303f4725b70057e17e02d94422dd762847872f2403015c8f100334b557e0131cb2abe5d7ebb4271401d38f608ef27d4dc803b803f6a153171e113b2c0638f0b406835d86a6d4961d6596fd99cb52cd00c02a4ce487baa8c961805edeb804de02b26015ccd0378ebb13afb9d7666ee9df88edd28ed64c500fffb8a71176bec1df800978a37b276e0159100f3c027e148c2335464ab208511ed4ec5760952c02419637bb02c9c0798601ac6ebb146451940f402246ac158b7dd33c3a1a9e016383e384d9ba8d3837ac19ee936119be22b99e00ef5d7b25d12ac463638b898a7bc32421803bde7859caa00116000127d1424493859655e3aa58004c7f1c5ad36d1c64812c0d8239dff118275fe536480c82720f677feaac3d0089c5c60f99f13eac63a580b166c357a86032cee7c9033859c8bbb70bb75c28a06e76fec49c78e0a30b724073119c53a25d5aa9e804e9c8ad1d2cb2aa381c90387d2cb368a8d0dd9f81d772f46f239516711d1c046a5c2ab85dd999e7e05f82d269383edd5acd1404df9493ce35f2421c860340049aaf978545f79140f0115a62cb88a0ad98601fc110bbbd9ef6004714032308526fa974736e081050cdc0cdaaa4eaa10c0fbc678579a576c6e02c8b8aba97b33c246c300e742c1651e7f1161a1807bccebe72bee7a20fc0e8d9022252a435f19c9a68094ddb56f6ce691b2f152c0138b208f910c5b6760326a4554b8a16bdff4b73403d7d7be07ce9db685bc9606f177bec8e3dfd223f039137574ded29fbf9c63806db64611d148586ec0fb07f3116be6ee3b3fa48045acde56b455b739023966127da890efc7a036588d62856b1cc6f402b8eff54fb06356ae8607fedd46e4e3bc13eac3001f253abadbfead02f3e386b80707ea781f67b0ab8fd8f0d17fac21bbecbc8a06e1e5a59bb6c855ebf006de4640355f30244241bceb813291b6b9135504b8f4d16d3816cdb9fd8f2a380969fdd39c2e9fd274101818033d82fb05bee8cdba57bbfafe2f5164ca4d0a6800d5460985def9e33c100c3cbd682e3374d9ce9a0a2065f106b239c558b6f083bfb7e6540427cbc238000840cc9bfbafd484e92c03ba14a974562506dd198273535421a33735524018c5071251e053104d79a880571e474f03ced34dcd16aca2e4e91cdc3a23803d512c37acf48b3900a3faea1f4c998e47123805306f3f8ab068dfa90c02ea0044866f9169195022cae000b08615928f348e3d13bbb2af05c176d45ac49e0140bbb49f8934502d673f78905c966080463c66a39e50f115dc9ef4c00a4a75fc1889b3dc784e6cba8444a0147534500a71029282c18e67201c015aa9957bd04096f8ad5700172b69dd3d98a9b7228f4f5706d90d83534500bc099d13e1a976265c70abd417fcce37becd009c61d8e6cf0389720138c3b1cd9e0712e4006b6aa173f1cf78753696014f57666bdc8aed8108c1333e5bcc0d4b8a01adf24e5497aab4bc682287c0f270b488a03d24aae7e68113243f009fcc81150f98b81f58e41e2d81d2fe392cc28430fcf682b830456929327f962981b73b974c6e50bb525cc46aac7755d8b20807ca97b8af428b30070b48d1c700a678e3804767af70116307c55844b5500754a3d4e9c53cdb7e652c25890f7586950f18510245631a449068569c08f330eb6d392fee13c700b516df672d35300087000053d21390ffba70d5234500af28ee64b44709767ba581bc98f5a9d98c648d1a72c08004180039800068000180005800038000780005 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                 exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 23165667924) (instOfNatNat (nat_lit 23165667924))) (@OfNat.ofNat Nat (nat_lit 23170949436) (instOfNatNat (nat_lit 23170949436))) (@OfNat.ofNat Nat (nat_lit 7205631279348230333135277042605630599118872515616655610906104435761777097262038654994399559797225929886687369755514853255788837987838541029352833697286066095127643302952009575248022500002616200964128944285601285212938460286758978682842473097262070255820106775552350677451404412598198072912255140252470486101195249671423292836717339104453682795057204988120370913771460983288706102305267686869964949310285273964648919790482499301709630990436075701242018430135909953299889054262511966371092463752982564893796843996559351912529591006220405537076417526958331610400984929397125961678129681007100590426091807155151929885854239026820351335952092015038857045774810466862761124456250103908808134665691365454807377494647475836988981921780232611960087316158335567863713309911579622929103931436875282460933338911225346381323003420537118134328276015446322274458690164234923590947582687163031180137692955537616712215471019379494028544595651086247322187688317474371542990219858112285162665239480389882697922965282843940467150579784812538096852288964926667382068793172500861658174701703233863503023070683344721072009105369762192894119411820080426636252444276550674624138683125694030850183190729270554132514360469210982307314998603909061484977464046853972291289964223396521193644040367399349711929217548377935136995381898842695164592526100731162666209228828210057206808144418909614065830787557960818085239135212907394995093799450726470325555286793757108823895812849014333724510481198331755753112792206907070004848251615780496069271485788233908812183702827853501789238397032910023607733619146790320094952185765462448819112810521611237147314919191092159124399544373127568950244892511773093223446244182783802328721311991770944771523827956639327761781976718056652510097216922273187019955086022670889472384586112081081205961390137201381066440293651245819507333149685185529565695046126225185678462040184604365794183902245506215123774123985958385203909279432439163948149683954711302147016881477400038694782064270906101793725652337061598762451991625771228843024282368792178164148033068068909651231548278880734320986310741349025496562768965636578897919995913605865783420853678553521629064476841799441053222037169100682703095661000084139149036755792595208325965596371099948533121472741928333215477209614839654328727378174653389889880164837842103124754283121570699628533599262291665343027843049092509893581477147364242123675745904853137095688051284338898420660594946140835679782092731915699964485787147682975090578628661527357804438623700256624897855279441990663064239736259310878866766894406363145179656495931154002836151947909183202624753802429522309403604360846024263705624667939683590708008515817905388059753635678729281817284946186766165080583412535539746269022858993853399472588016271993490171358368389547582536954189140370156153185424275482814927435466332446554561695220899619731754107889273427849418948203278939116702198091809680510495249876187932598842383289962380184888839725494679404800042449674330983169935905069251191244788881582328147929613067192467068870333123648099379747873032924137780790488674692894267155778857662816014165265788405354773337569832730304583956112628285900344275881743505134789082057031327795239155389988457627464861603253612642037895737148977907681220687328639146595877948208784888712181571261400110188393057601863999602451006371677907717949164977092390112833465015347409673479911939384800709596765522960615105372786989886427673090049738395412937774579061222303887200055780117648837231626831370476188266909152253521388053042519341061957838176332128886373775372872772478799644011444731143414176726920795622785679365) (instOfNatNat (nat_lit 7205631279348230333135277042605630599118872515616655610906104435761777097262038654994399559797225929886687369755514853255788837987838541029352833697286066095127643302952009575248022500002616200964128944285601285212938460286758978682842473097262070255820106775552350677451404412598198072912255140252470486101195249671423292836717339104453682795057204988120370913771460983288706102305267686869964949310285273964648919790482499301709630990436075701242018430135909953299889054262511966371092463752982564893796843996559351912529591006220405537076417526958331610400984929397125961678129681007100590426091807155151929885854239026820351335952092015038857045774810466862761124456250103908808134665691365454807377494647475836988981921780232611960087316158335567863713309911579622929103931436875282460933338911225346381323003420537118134328276015446322274458690164234923590947582687163031180137692955537616712215471019379494028544595651086247322187688317474371542990219858112285162665239480389882697922965282843940467150579784812538096852288964926667382068793172500861658174701703233863503023070683344721072009105369762192894119411820080426636252444276550674624138683125694030850183190729270554132514360469210982307314998603909061484977464046853972291289964223396521193644040367399349711929217548377935136995381898842695164592526100731162666209228828210057206808144418909614065830787557960818085239135212907394995093799450726470325555286793757108823895812849014333724510481198331755753112792206907070004848251615780496069271485788233908812183702827853501789238397032910023607733619146790320094952185765462448819112810521611237147314919191092159124399544373127568950244892511773093223446244182783802328721311991770944771523827956639327761781976718056652510097216922273187019955086022670889472384586112081081205961390137201381066440293651245819507333149685185529565695046126225185678462040184604365794183902245506215123774123985958385203909279432439163948149683954711302147016881477400038694782064270906101793725652337061598762451991625771228843024282368792178164148033068068909651231548278880734320986310741349025496562768965636578897919995913605865783420853678553521629064476841799441053222037169100682703095661000084139149036755792595208325965596371099948533121472741928333215477209614839654328727378174653389889880164837842103124754283121570699628533599262291665343027843049092509893581477147364242123675745904853137095688051284338898420660594946140835679782092731915699964485787147682975090578628661527357804438623700256624897855279441990663064239736259310878866766894406363145179656495931154002836151947909183202624753802429522309403604360846024263705624667939683590708008515817905388059753635678729281817284946186766165080583412535539746269022858993853399472588016271993490171358368389547582536954189140370156153185424275482814927435466332446554561695220899619731754107889273427849418948203278939116702198091809680510495249876187932598842383289962380184888839725494679404800042449674330983169935905069251191244788881582328147929613067192467068870333123648099379747873032924137780790488674692894267155778857662816014165265788405354773337569832730304583956112628285900344275881743505134789082057031327795239155389988457627464861603253612642037895737148977907681220687328639146595877948208784888712181571261400110188393057601863999602451006371677907717949164977092390112833465015347409673479911939384800709596765522960615105372786989886427673090049738395412937774579061222303887200055780117648837231626831370476188266909152253521388053042519341061957838176332128886373775372872772478799644011444731143414176726920795622785679365)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece529_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece529_q852_oai
