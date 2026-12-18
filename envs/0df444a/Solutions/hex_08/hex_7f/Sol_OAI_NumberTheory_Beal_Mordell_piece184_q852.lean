-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece184_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:31:01.502874+00:00
-- url     : https://prove2.me/submissions/cc86857b-9c4d-4393-8813-52da0f290fab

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
private theorem piece184_q852_oai : Chunk 3820500000 3820702408 :=
  certify 0x29b798e9bf7000116d0c0c3efbf0cc47cec8828603d4e583e7ce8488fcf140b7d96763f72454292860304689c659dac8d2e3140a7e576a0d3678d69a080f958e39aad1f13270c500841017afe42e4ca7a0291bc048796dc7d0b43036b658871e093adb80fdd74df6c405705fb0c05f420101e1e231127e01996b660c237485e9040337154ea579131a816102489fc07ce57cfc0a8a45033c424b3ca208188461d5a7bc3888cfc08873510ae25ba2637e0332a1d9bb71f1048e994b021f86dfb15e0dd2c6466678104c89f5da70d4abc1d0d3c0a4fa9c25c6eda275a081e15783bcce03121c1f12c018f8064c5d3c5dd17e0328460ea958e8a885f0d3406d7807bf8470c009e80a0ab5c76e64443a0c384d0212e8a4cf11ca47258206f57688d7c4203196a6cb0265cc95c392cc0cc6a181f9ee4e962b57e33901e88eac12df156ef30949a042cb9be0f3886b398614b02964ab237de572b8f6180d5ace527708e76aefc06cb2c68027cf0989d4e9607951250393c5b5f4f4081c204fe113daaee204e680f73663477d947172fc04da3fe4dfe4143767169604345ce78c482d6ad3f0002e8c59732bd41a918a037f0ded86bb9f67a2574b01ca6febfacb6dff1afae5803db38167fb16fd63d002edaed6a63b4b0d94a380c7e54d3a715c5bf2951c07fb09ca71cd8a869e80b9b933c339358b0c091c0d3834d76d9f15881367000e698bcea23354901d7cf0d1c7df7329d810890b271bff3a07836c903c39594a178802a5d80ce65bfe8ec916a0f59d2c059196ba8df7be7e3fe8e03d928423c305d702a994b013f120f0d2c9a4927a011df81349970ddeddec702db9347cfd79df39ca180e299e8925a3d05033f49006394f4aebd78fddd805ab6ef65ea4d0a1cad1c086a87e6f1017b9e7600ff39ac46ccdfd5b94c7027dc0dd2c5adb44d7a048693682ee5508f7053240cd75e3c934be0b0cca28142f7c953db267c450f1c0ae26274f2b3b0377603e28d9fb7119fdf4d4302e953016aeec75ccd28a031b609fb0dbd84d9dd4700f2f738727eb572facc4caaa0559490de96296336fe453c5071f3708370463810ec2f0f983e243503101bb979c51c01c328a01c7f14f40d6f21ce403c401b2563b6d36e01e200d92b1db69b70318616cf37a26205da181c7e717c14ce7139ab0c05aff08c5bcb30d091a2800027ef35ff019cdc0be90daf5a302ae827e018a4c9e012f5980833140165db6595633ebc67c03a5ec81bd2c20bde3fc32dbf51ad7e5c975c6e6e028d6bf2e4bae373702bb255b96d18a2e33c8a011f41dded0e19336283bb0f640f79b498b982da16df2a845083d894f7cff514019e0625db25b57c2390fa5ac80788ed5d6ec94fd38fd79e10e996355732778a01ddcd558ea23da43143005732f2d2a08dede882013827ff0ea2141cc6067b0b6400e2647f3acf0296dfbbefdaeab9bcae6c14303e80fbb8c7da8b099f804640868fe364b84b50c03377ba07379d02117a852880dd4519e133f9934fdc81ef483ea421161218052c16a0801f3d663b30077d9020820c2b4afb3bd71f4cc1128af858be8b5c30032456c977151975892d4d2b800a27a5fb1ec1434fef92669ef7ccfbf69f80cace8ea16e55b48730c094133d50dd45ac12a0805df90d79e364a613dc757d5c07e5a1ac9ce535deb1761489383489ad37140696ccf397fc4857ba8ea9e07a98f669f2bc75c3504092037782dc2d06651e2809d370eecc903e44c10c02848949308b1aecb540adcae03cf7b87720c9aef64d792ee88e356580ec29a03e826a63f9085b67d040094b1d27691e62f3c9329e00c90e9cbef201936f6132f4aaf6eb1dc6249ea7813f8f0e6c680dd47ef0c00cd352011cb1799a2916f1ae042a122ef51c9eaee3da4fba51699af2d71bebe9e0758970294ab61ebcf4029ffb3ac8c0869c8913f83ac810e86f2b56f42ccdbfb2ef026eab85fb98ca329e00774a4c82da9f4e5b0408d74e0b0798822df24ea9e005c76938cac3e9a5d040800d47ffff8000e8000c800017ffff8000280000 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                            exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 3820500000) (instOfNatNat (nat_lit 3820500000))) (@OfNat.ofNat Nat (nat_lit 3820702408) (instOfNatNat (nat_lit 3820702408))) (@OfNat.ofNat Nat (nat_lit 2796045825084759650572457608326033301956120469395658292035580909931216174655468804972624199047277773738470984912152270556173576590734707437291378708115174088662697828779181219464926724554240764058108481601417622813099810042587368977497770078675051149798812096483429155812772368935807225630633002963084984750271023510688456210256845299972847943966735588714577720644515382576221368571192765777182159315442638851743166057017420233358359216839967034788447834979864376720025542215488206496702530335251432245044465264225006948301352063080864955614229444635105222909827315023585780287694268022895607322171222465808811795258131122192548682658780612310426103030355553968759764030325153557838858260755790117755314211191257900097433898931685325792587036971360833533045077380889464746500857289291742847359029285911602245894675949637823723713168917389462094274625068138382482670836218739611426241463731090799121413445199992682918654447521269742819206337991786373180993074010732763870550797660805978675415040458612594515543845760089474246479657553095683151839356276077164668596971433109545664233437962342073055873168288852449188985508234487203611215260914285359779161997424332407869643395776142183913119655349917208135233634525155471665945374548090180909857516380600460710767657564188478872322659675167707879375246294637980760934747506923283842777081492552728241436638525491357750349966748602351413243931722880085768754404496835679151294938765732125973216035251108312491609385066370881841368867067979009730719204751518218476862195386861342587697929453268142876330108682804826156813765706593954941863610181318693124192113053483515258913540426341254966139640247593504720516003867076237276492427433441978840929121056494209070758166317533153005057911673471865956432563148452861883396897497281636165622624057385072237792476042829633827338704058756844962438459213399165854436981559906962525768770908999962869942513078602576456430922730924178153309840121541117329342814555780696470432867371295159081913975741624128147766761850816603621646077264183706974343415946597693091207239086201108372722000905645606873946547490742155062140468283894902148473216368103518812281934885317127776538673819103941705977337393411423384948368279779156605548143450663213828818728767164744412597149550986769481860748341752513947402469099196104365496128998617446596367180262118343037252658114164204389752021154095799472022291334521247272162304014156022294861466424661947211205441864505433905821308293362429191493464201882396455392053695585680052749313430303123768970030357971853712650391543185966994554645402857831238029074587529665323937426947425285422589575764919712319470149396527140371487190110052625745254544480989746119576351168524471631301461676015804397164071506653995345463758726752305652832941333187417784244265021215767993006910969005294090050909090755605454035986301195698684751508321926829829175142918240580021188632842175362668276379028783590367127965855913359171691864249807719036055517160802276575100941350513719043603794421558319117850652105817463213730578487973431302009069410520373618417016917530942929569939320675282629732256986614276465064913839068149727776995294463472449663555252010012707941678900263155129231002792101992002747093512570843123085155286221264130813961465027517318663478138769342824931437630336814161787203651594523928811448144037465765691289686550507496953698792681259388734822150165130172322090859720744356786300925787777042480345891825780299103668429248491556084196172925965838122684925511405368727489878406105318465994752) (instOfNatNat (nat_lit 2796045825084759650572457608326033301956120469395658292035580909931216174655468804972624199047277773738470984912152270556173576590734707437291378708115174088662697828779181219464926724554240764058108481601417622813099810042587368977497770078675051149798812096483429155812772368935807225630633002963084984750271023510688456210256845299972847943966735588714577720644515382576221368571192765777182159315442638851743166057017420233358359216839967034788447834979864376720025542215488206496702530335251432245044465264225006948301352063080864955614229444635105222909827315023585780287694268022895607322171222465808811795258131122192548682658780612310426103030355553968759764030325153557838858260755790117755314211191257900097433898931685325792587036971360833533045077380889464746500857289291742847359029285911602245894675949637823723713168917389462094274625068138382482670836218739611426241463731090799121413445199992682918654447521269742819206337991786373180993074010732763870550797660805978675415040458612594515543845760089474246479657553095683151839356276077164668596971433109545664233437962342073055873168288852449188985508234487203611215260914285359779161997424332407869643395776142183913119655349917208135233634525155471665945374548090180909857516380600460710767657564188478872322659675167707879375246294637980760934747506923283842777081492552728241436638525491357750349966748602351413243931722880085768754404496835679151294938765732125973216035251108312491609385066370881841368867067979009730719204751518218476862195386861342587697929453268142876330108682804826156813765706593954941863610181318693124192113053483515258913540426341254966139640247593504720516003867076237276492427433441978840929121056494209070758166317533153005057911673471865956432563148452861883396897497281636165622624057385072237792476042829633827338704058756844962438459213399165854436981559906962525768770908999962869942513078602576456430922730924178153309840121541117329342814555780696470432867371295159081913975741624128147766761850816603621646077264183706974343415946597693091207239086201108372722000905645606873946547490742155062140468283894902148473216368103518812281934885317127776538673819103941705977337393411423384948368279779156605548143450663213828818728767164744412597149550986769481860748341752513947402469099196104365496128998617446596367180262118343037252658114164204389752021154095799472022291334521247272162304014156022294861466424661947211205441864505433905821308293362429191493464201882396455392053695585680052749313430303123768970030357971853712650391543185966994554645402857831238029074587529665323937426947425285422589575764919712319470149396527140371487190110052625745254544480989746119576351168524471631301461676015804397164071506653995345463758726752305652832941333187417784244265021215767993006910969005294090050909090755605454035986301195698684751508321926829829175142918240580021188632842175362668276379028783590367127965855913359171691864249807719036055517160802276575100941350513719043603794421558319117850652105817463213730578487973431302009069410520373618417016917530942929569939320675282629732256986614276465064913839068149727776995294463472449663555252010012707941678900263155129231002792101992002747093512570843123085155286221264130813961465027517318663478138769342824931437630336814161787203651594523928811448144037465765691289686550507496953698792681259388734822150165130172322090859720744356786300925787777042480345891825780299103668429248491556084196172925965838122684925511405368727489878406105318465994752)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece184_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece184_q852_oai
