-- Prove2me | Definitions.hex_82.hex_9b.Def_HodgeComputerFormal_CechDeRham_KunnethPushforward1
-- name    : HodgeComputerFormal_CechDeRham_KunnethPushforward1
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:36:18.982272+00:00
-- url     : https://prove2.me/theorems/829b9972-72ed-5fe2-bd6b-145414f2aa39
-- title:
--   KunnethPushforward1: `H_dR_cast`, `HdRTensor.{proj,single,cast}`, & `kunnethPushforward`
-- statement:
--   Defines degree casts on `H_dR`, bidegree projections/inclusions on `HdRTensor`, the Künneth
--   slant-product pushforward `kunnethPushforward`, and the bundled theorem statements for cup
--   associativity, projection formula, and eigenspace collapse.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/formal/lean/HodgeComputer/Constructions/CechDeRham/KunnethPushforward.lean

import Definitions.hex_9d.hex_97.Def_HodgeComputerFormal_CechDeRham_KunnethAPI

/-!
# KunnethPushforward1: `H_dR_cast`, `HdRTensor.{proj,single,cast}`, & `kunnethPushforward`

Defines degree casts on `H_dR`, bidegree projections/inclusions on `HdRTensor`, the Künneth
slant-product pushforward `kunnethPushforward`, and the bundled theorem statements for cup
associativity, projection formula, and eigenspace collapse.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace TensorProduct

namespace HodgeComputer.CechDeRham

universe u

section HdRCast

variable {K : Type u} [CommRing K]

def H_dR_cast {X : Scheme.{u}} [X.IsSeparated] (sX : X ⟶ Spec (CommRingCat.of K))
    (hX : Nonempty (FinAffineCover X)) {m n : ℤ} (h : m = n) :
    H_dR sX hX m ≃ₗ[K] H_dR sX hX n :=
  KComplex.H_equiv (cechDeRhamComplex sX (Classical.choice hX)) h

lemma H_dR_cast_refl {X : Scheme.{u}} [X.IsSeparated] (sX : X ⟶ Spec (CommRingCat.of K))
    (hX : Nonempty (FinAffineCover X)) (m : ℤ) :
    H_dR_cast sX hX (rfl : m = m) = LinearEquiv.refl K (H_dR sX hX m) :=
  rfl

lemma H_dR_cast_trans {X : Scheme.{u}} [X.IsSeparated] (sX : X ⟶ Spec (CommRingCat.of K))
    (hX : Nonempty (FinAffineCover X)) {l m n : ℤ} (h1 : l = m) (h2 : m = n) (x : H_dR sX hX l) :
    H_dR_cast sX hX h2 (H_dR_cast sX hX h1 x) = H_dR_cast sX hX (h1.trans h2) x := by
  subst h1; subst h2; rfl

lemma H_dR_cast_symm {X : Scheme.{u}} [X.IsSeparated] (sX : X ⟶ Spec (CommRingCat.of K))
    (hX : Nonempty (FinAffineCover X)) {m n : ℤ} (h : m = n) :
    (H_dR_cast sX hX h).symm = H_dR_cast sX hX h.symm := by
  subst h; rfl

lemma H_dR_cast_pullback {X Y : Scheme.{u}} [X.IsSeparated] [Y.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {f : X ⟶ Y} (hf : f ≫ sY = sX)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    {m n : ℤ} (h : m = n) (x : H_dR sY hY m) :
    H_dR_pullback hf hX hY n (H_dR_cast sY hY h x) =
      H_dR_cast sX hX h (H_dR_pullback hf hX hY m x) := by
  subst h; rfl

end HdRCast

section SingleSummand

variable {K : Type u} [Field K]
variable {X Y P : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
  {sY : Y ⟶ Spec (CommRingCat.of K)} {sP : P ⟶ Spec (CommRingCat.of K)}

/-- Projection of `HdRTensor sX hX sY hY n` onto its `(p, q)` bidegree summand (`p + q = n`). -/
def HdRTensor.proj (sX : X ⟶ Spec (CommRingCat.of K)) (hX : Nonempty (FinAffineCover X))
    (sY : Y ⟶ Spec (CommRingCat.of K)) (hY : Nonempty (FinAffineCover Y))
    {n : ℕ} (p q : ℕ) (h : p + q = n) :
    HdRTensor sX hX sY hY n →ₗ[K] H_dR sX hX (Int.ofNat p) ⊗[K] H_dR sY hY (Int.ofNat q) where
  toFun z := z p q ⟨h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Inclusion of a single `(p, q)` bidegree summand into `HdRTensor sX hX sY hY (p + q)`. -/
def HdRTensor.single (sX : X ⟶ Spec (CommRingCat.of K)) (hX : Nonempty (FinAffineCover X))
    (sY : Y ⟶ Spec (CommRingCat.of K)) (hY : Nonempty (FinAffineCover Y))
    (p q : ℕ) :
    H_dR sX hX (Int.ofNat p) ⊗[K] H_dR sY hY (Int.ofNat q) →ₗ[K]
      HdRTensor sX hX sY hY (p + q) where
  toFun v p' q' _ :=
    if hp : p' = p then
      if hq : q' = q then hp ▸ hq ▸ v else 0
    else 0
  map_add' v₁ v₂ := by
    funext p' q' h
    by_cases hp : p' = p
    · subst hp; by_cases hq : q' = q
      · subst hq; simp
      · simp [hq]
    · simp [hp]
  map_smul' r v := by
    funext p' q' h
    by_cases hp : p' = p
    · subst hp; by_cases hq : q' = q
      · subst hq; simp
      · simp [hq]
    · simp [hp]

@[simp]
lemma HdRTensor.proj_single_self (sX : X ⟶ Spec (CommRingCat.of K))
    (hX : Nonempty (FinAffineCover X)) (sY : Y ⟶ Spec (CommRingCat.of K))
    (hY : Nonempty (FinAffineCover Y)) (p q : ℕ)
    (v : H_dR sX hX (Int.ofNat p) ⊗[K] H_dR sY hY (Int.ofNat q)) :
    HdRTensor.proj sX hX sY hY p q rfl (HdRTensor.single sX hX sY hY p q v) = v := by
  simp [HdRTensor.proj, HdRTensor.single]

lemma HdRTensor.proj_single_ne (sX : X ⟶ Spec (CommRingCat.of K))
    (hX : Nonempty (FinAffineCover X)) (sY : Y ⟶ Spec (CommRingCat.of K))
    (hY : Nonempty (FinAffineCover Y)) {p q p' q' : ℕ} (h : p' + q' = p + q) (hne : p' ≠ p)
    (v : H_dR sX hX (Int.ofNat p) ⊗[K] H_dR sY hY (Int.ofNat q)) :
    HdRTensor.proj sX hX sY hY p' q' h (HdRTensor.single sX hX sY hY p q v) = 0 := by
  simp [HdRTensor.proj, HdRTensor.single, hne]

/-- Cast `HdRTensor sX hX sY hY m` to `HdRTensor sX hX sY hY n` along `m = n`. -/
def HdRTensor.cast (sX : X ⟶ Spec (CommRingCat.of K)) (hX : Nonempty (FinAffineCover X))
    (sY : Y ⟶ Spec (CommRingCat.of K)) (hY : Nonempty (FinAffineCover Y))
    {m n : ℕ} (h : m = n) :
    HdRTensor sX hX sY hY m ≃ₗ[K] HdRTensor sX hX sY hY n where
  toFun z p q hpq := z p q ⟨hpq.down.trans h.symm⟩
  invFun z p q hpq := z p q ⟨hpq.down.trans h⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma HdRTensor.eq_sum_single (sX : X ⟶ Spec (CommRingCat.of K))
    (hX : Nonempty (FinAffineCover X)) (sY : Y ⟶ Spec (CommRingCat.of K))
    (hY : Nonempty (FinAffineCover Y)) (n : ℕ) (z : HdRTensor sX hX sY hY n) :
    z = ∑ a : Fin (n + 1),
      HdRTensor.cast sX hX sY hY (show a.1 + (n - a.1) = n by omega)
        (HdRTensor.single sX hX sY hY a.1 (n - a.1) (z a.1 (n - a.1) ⟨by omega⟩)) := by
  funext p q h
  have hp : p ≤ n := by have := h.down; omega
  have hq : q = n - p := by have := h.down; omega
  subst hq
  rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_apply]
  rw [Finset.sum_eq_single_of_mem (⟨p, by omega⟩ : Fin (n + 1)) (Finset.mem_univ _)]
  · change z p (n - p) h =
      HdRTensor.single sX hX sY hY p (n - p) (z p (n - p) ⟨by omega⟩) p (n - p) ⟨rfl⟩
    simp [HdRTensor.single]
  · intro a _ hne
    have hne' : p ≠ a.1 := fun he => hne (Fin.ext he.symm)
    change HdRTensor.single sX hX sY hY a.1 (n - a.1) (z a.1 (n - a.1) ⟨by omega⟩) p (n - p)
        ⟨by omega⟩ = 0
    simp [HdRTensor.single, hne']

end SingleSummand

section Pushforward

variable {K : Type u} [Field K]
variable {X Y P : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
  {sY : Y ⟶ Spec (CommRingCat.of K)} {sP : P ⟶ Spec (CommRingCat.of K)}
  [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]

/-- **Künneth Slant Product / Fiber Pushforward:**
given a trace functional `tr : H^d_dR(Y) →ₗ[K] K`, projects `H^{p+d}_dR(P)` via Künneth onto
`H^p_dR(X) ⊗_K H^d_dR(Y)` and evaluates `id ⊗ tr` to land in `H^p_dR(X)`. -/
def kunnethPushforward (D : KProdData sX sY sP)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hP : Nonempty (FinAffineCover P)) (p d : ℕ)
    (tr : H_dR sY hY (Int.ofNat d) →ₗ[K] K) :
    H_dR sP hP (Int.ofNat (p + d)) →ₗ[K] H_dR sX hX (Int.ofNat p) :=
  (TensorProduct.rid K (H_dR sX hX (Int.ofNat p))).toLinearMap ∘ₗ
    tr.lTensor (H_dR sX hX (Int.ofNat p)) ∘ₗ
    HdRTensor.proj sX hX sY hY p d rfl ∘ₗ
    (H_dR_kunnethEquiv D hX hY hP (p + d)).symm.toLinearMap

lemma kunnethPushforward_kunnethMap (D : KProdData sX sY sP)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hP : Nonempty (FinAffineCover P)) (p d : ℕ)
    (tr : H_dR sY hY (Int.ofNat d) →ₗ[K] K) (t : HdRTensor sX hX sY hY (p + d)) :
    kunnethPushforward D hX hY hP p d tr (H_dR_kunnethMap D hX hY hP (p + d) t) =
      (TensorProduct.rid K (H_dR sX hX (Int.ofNat p)))
        (tr.lTensor (H_dR sX hX (Int.ofNat p)) (t p d ⟨rfl⟩)) := by
  unfold kunnethPushforward
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  have hinv : (H_dR_kunnethEquiv D hX hY hP (p + d)).symm
      (H_dR_kunnethMap D hX hY hP (p + d) t) = t :=
    (H_dR_kunnethEquiv D hX hY hP (p + d)).symm_apply_apply t
  rw [hinv]
  rfl

lemma kunnethPushforward_single_tmul (D : KProdData sX sY sP)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hP : Nonempty (FinAffineCover P)) (p d : ℕ)
    (tr : H_dR sY hY (Int.ofNat d) →ₗ[K] K)
    (u : H_dR sX hX (Int.ofNat p)) (v : H_dR sY hY (Int.ofNat d)) :
    kunnethPushforward D hX hY hP p d tr
        (H_dR_kunnethMap D hX hY hP (p + d) (HdRTensor.single sX hX sY hY p d (u ⊗ₜ[K] v))) =
      tr v • u := by
  rw [kunnethPushforward_kunnethMap]
  change (TensorProduct.rid K _) (tr.lTensor _ (HdRTensor.proj sX hX sY hY p d rfl
    (HdRTensor.single sX hX sY hY p d (u ⊗ₜ[K] v)))) = _
  rw [HdRTensor.proj_single_self, LinearMap.lTensor_tmul, TensorProduct.rid_tmul]

end Pushforward

/-- Bundled associativity of `cechCup` and `H_dR_cup`. -/
structure KunnethCupAssocBundle : Prop where
  cechCup_assoc : ∀ {K : Type u} [CommRing K] {X : Scheme.{u}}
    (sX : X ⟶ Spec (CommRingCat.of K)) (U : FinAffineCover X) (l m n : ℕ)
    (x : (cechDeRhamBicomplex sX U).totObj l)
    (y : (cechDeRhamBicomplex sX U).totObj m)
    (z : (cechDeRhamBicomplex sX U).totObj n),
    cechTotCast (cechDeRhamBicomplex sX U) (Nat.add_assoc l m n)
        (cechCup sX U (l + m) n (cechCup sX U l m x y) z) =
      cechCup sX U l (m + n) x (cechCup sX U m n y z)
  H_dR_cup_assoc : ∀ {K : Type u} [CommRing K] {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) (hX : Nonempty (FinAffineCover X)) (l m n : ℕ)
    (a : H_dR sX hX (Int.ofNat l)) (b : H_dR sX hX (Int.ofNat m)) (c : H_dR sX hX (Int.ofNat n)),
    H_dR_cast sX hX (congrArg Int.ofNat (Nat.add_assoc l m n))
        (H_dR_cup sX hX (l + m) n (H_dR_cup sX hX l m a b) c) =
      H_dR_cup sX hX l (m + n) a (H_dR_cup sX hX m n b c)

/-- Bundled single-summand Künneth formula, pushforward naturality, and projection formulas. -/
structure KunnethPushforwardBundle : Prop where
  H_dR_kunnethMap_single_tmul : ∀ {K : Type u} [Field K] {X Y P : Scheme.{u}}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {sP : P ⟶ Spec (CommRingCat.of K)} [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
    (D : KProdData sX sY sP) (hX : Nonempty (FinAffineCover X))
    (hY : Nonempty (FinAffineCover Y)) (hP : Nonempty (FinAffineCover P)) (p q : ℕ)
    (u : H_dR sX hX (Int.ofNat p)) (v : H_dR sY hY (Int.ofNat q)),
    H_dR_kunnethMap D hX hY hP (p + q)
        (HdRTensor.single sX hX sY hY p q (u ⊗ₜ[K] v)) =
      H_dR_cup sP hP p q
        (H_dR_pullback D.h₁ hP hX (Int.ofNat p) u)
        (H_dR_pullback D.h₂ hP hY (Int.ofNat q) v)
  H_dR_kunnethMap_cast : ∀ {K : Type u} [Field K] {X Y P : Scheme.{u}}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {sP : P ⟶ Spec (CommRingCat.of K)} [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
    (D : KProdData sX sY sP) (hX : Nonempty (FinAffineCover X))
    (hY : Nonempty (FinAffineCover Y)) (hP : Nonempty (FinAffineCover P))
    {m n : ℕ} (h : m = n) (z : HdRTensor sX hX sY hY m),
    H_dR_kunnethMap D hX hY hP n (HdRTensor.cast sX hX sY hY h z) =
      H_dR_cast sP hP (congrArg Int.ofNat h) (H_dR_kunnethMap D hX hY hP m z)
  kunnethPushforward_natural_left : ∀ {K : Type u} [Field K] {X Y P X' P' : Scheme.{u}}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {sP : P ⟶ Spec (CommRingCat.of K)}
    [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated] [X'.IsSeparated] [P'.IsSeparated]
    {sX' : X' ⟶ Spec (CommRingCat.of K)} {sP' : P' ⟶ Spec (CommRingCat.of K)}
    {D' : KProdData sX' sY sP'} {D : KProdData sX sY sP}
    (F : KProdHom D' D) (_ : F.fY = 𝟙 Y)
    (hX' : Nonempty (FinAffineCover X')) (hP' : Nonempty (FinAffineCover P'))
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hP : Nonempty (FinAffineCover P)) (p d : ℕ)
    (tr : H_dR sY hY (Int.ofNat d) →ₗ[K] K)
    (z : H_dR sP hP (Int.ofNat (p + d))),
    H_dR_pullback F.hX hX' hX (Int.ofNat p) (kunnethPushforward D hX hY hP p d tr z) =
      kunnethPushforward D' hX' hY hP' p d tr
        (H_dR_pullback F.hP hP' hP (Int.ofNat (p + d)) z)
  H_dR_cup_kunneth_single_pullback : ∀ {K : Type u} [Field K] {X Y P : Scheme.{u}}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {sP : P ⟶ Spec (CommRingCat.of K)} [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
    (D : KProdData sX sY sP) (hX : Nonempty (FinAffineCover X))
    (hY : Nonempty (FinAffineCover Y)) (hP : Nonempty (FinAffineCover P)) (p' q' q₂ : ℕ)
    (t : H_dR sX hX (Int.ofNat p') ⊗[K] H_dR sY hY (Int.ofNat q'))
    (w : H_dR sY hY (Int.ofNat q₂)),
    H_dR_cast sP hP (congrArg Int.ofNat (Nat.add_assoc p' q' q₂))
        (H_dR_cup sP hP (p' + q') q₂
          (H_dR_kunnethMap D hX hY hP (p' + q') (HdRTensor.single sX hX sY hY p' q' t))
          (H_dR_pullback D.h₂ hP hY (Int.ofNat q₂) w)) =
      H_dR_kunnethMap D hX hY hP (p' + (q' + q₂))
        (HdRTensor.single sX hX sY hY p' (q' + q₂)
          (TensorProduct.map LinearMap.id (LinearMap.flip (H_dR_cup sY hY q' q₂) w) t))
  kunnethPushforward_cup_pullback : ∀ {K : Type u} [Field K] {X Y P : Scheme.{u}}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {sP : P ⟶ Spec (CommRingCat.of K)} [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
    (D : KProdData sX sY sP) (hX : Nonempty (FinAffineCover X))
    (hY : Nonempty (FinAffineCover Y)) (hP : Nonempty (FinAffineCover P))
    (p q₁ q₂ d : ℕ) (hq : q₁ + q₂ = d)
    (tr : H_dR sY hY (Int.ofNat d) →ₗ[K] K)
    (u : H_dR sX hX (Int.ofNat p)) (v : H_dR sY hY (Int.ofNat q₁))
    (w : H_dR sY hY (Int.ofNat q₂)),
    kunnethPushforward D hX hY hP p d tr
        (H_dR_cast sP hP (congrArg Int.ofNat (by omega : (p + q₁) + q₂ = p + d))
          (H_dR_cup sP hP (p + q₁) q₂
            (H_dR_kunnethMap D hX hY hP (p + q₁) (HdRTensor.single sX hX sY hY p q₁ (u ⊗ₜ[K] v)))
            (H_dR_pullback D.h₂ hP hY (Int.ofNat q₂) w))) =
      tr (H_dR_cast sY hY (congrArg Int.ofNat hq)
        (H_dR_cup sY hY q₁ q₂ v w)) • u
  kunnethPushforward_cup_pullback_eq : ∀ {K : Type u} [Field K] {X Y P : Scheme.{u}}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {sP : P ⟶ Spec (CommRingCat.of K)} [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
    (D : KProdData sX sY sP) (hX : Nonempty (FinAffineCover X))
    (hY : Nonempty (FinAffineCover Y)) (hP : Nonempty (FinAffineCover P))
    (p q₁ q₂ d : ℕ) (hq : q₁ + q₂ = d)
    (tr : H_dR sY hY (Int.ofNat d) →ₗ[K] K)
    (z : H_dR sP hP (Int.ofNat (p + q₁))) (w : H_dR sY hY (Int.ofNat q₂)),
    kunnethPushforward D hX hY hP p d tr
        (H_dR_cast sP hP (congrArg Int.ofNat (by omega : (p + q₁) + q₂ = p + d))
          (H_dR_cup sP hP (p + q₁) q₂ z (H_dR_pullback D.h₂ hP hY (Int.ofNat q₂) w))) =
      (TensorProduct.rid K (H_dR sX hX (Int.ofNat p)))
        ((tr ∘ₗ (H_dR_cast sY hY (congrArg Int.ofNat hq)).toLinearMap ∘ₗ
            LinearMap.flip (H_dR_cup sY hY q₁ q₂) w).lTensor (H_dR sX hX (Int.ofNat p))
          (HdRTensor.proj sX hX sY hY p q₁ rfl
            ((H_dR_kunnethEquiv D hX hY hP (p + q₁)).symm z)))
  HdRTensor_proj_ne_zero_of_kunnethPushforward_cup_pullback_ne_zero :
    ∀ {K : Type u} [Field K] {X Y P : Scheme.{u}}
      {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
      {sP : P ⟶ Spec (CommRingCat.of K)} [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
      (D : KProdData sX sY sP) (hX : Nonempty (FinAffineCover X))
      (hY : Nonempty (FinAffineCover Y)) (hP : Nonempty (FinAffineCover P))
      (p q₁ q₂ d : ℕ) (hq : q₁ + q₂ = d)
      (tr : H_dR sY hY (Int.ofNat d) →ₗ[K] K)
      (z : H_dR sP hP (Int.ofNat (p + q₁))) (w : H_dR sY hY (Int.ofNat q₂)),
      kunnethPushforward D hX hY hP p d tr
          (H_dR_cast sP hP (congrArg Int.ofNat (by omega : (p + q₁) + q₂ = p + d))
            (H_dR_cup sP hP (p + q₁) q₂ z (H_dR_pullback D.h₂ hP hY (Int.ofNat q₂) w))) ≠ 0 →
      HdRTensor.proj sX hX sY hY p q₁ rfl ((H_dR_kunnethEquiv D hX hY hP (p + q₁)).symm z) ≠ 0

/-- Bundled dual extraction and Künneth eigenspace collapse theorems over a field `K`. -/
structure KunnethEigenspaceBundle : Prop where
  exists_ker_ne_zero_of_tensor_vanish : ∀ {K : Type u} [Field K] {V W W' : Type u}
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W']
    (r : W →ₗ[K] W') (t : V ⊗[K] W), t ≠ 0 → TensorProduct.map LinearMap.id r t = 0 →
    ∃ w : W, w ≠ 0 ∧ r w = 0
  kunneth_eigenspace_collapse : ∀ {K : Type u} [Field K] {X Y P : Scheme.{u}}
    [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {sP : P ⟶ Spec (CommRingCat.of K)}
    (D : KProdData sX sY sP) (hX : Nonempty (FinAffineCover X))
    (hY : Nonempty (FinAffineCover Y)) (hP : Nonempty (FinAffineCover P))
    {ω : Y ⟶ Y} (hω : ω ≫ sY = sY) (Hω : KProdHom D D),
    Hω.fX = 𝟙 X → Hω.fY = ω →
    ∀ (lam : K) (n q₀ : ℕ) (hq₀ : q₀ ≤ n),
    (∀ q : ℕ, q ≠ q₀ →
      Subsingleton (LinearMap.ker (H_dR_pullback hω hY hY (Int.ofNat q) - lam • LinearMap.id))) →
    ∀ (z : H_dR sP hP (Int.ofNat n)),
    H_dR_pullback Hω.hP hP hP (Int.ofNat n) z = lam • z →
    (∀ (p q : ℕ) (h : p + q = n), q ≠ q₀ →
      HdRTensor.proj sX hX sY hY p q h ((H_dR_kunnethEquiv D hX hY hP n).symm z) = 0) ∧
    HdRTensor.proj sX hX sY hY (n - q₀) q₀ (by omega) ((H_dR_kunnethEquiv D hX hY hP n).symm z) ∈
      LinearMap.range (TensorProduct.map
        (LinearMap.id : H_dR sX hX (Int.ofNat (n - q₀)) →ₗ[K] H_dR sX hX (Int.ofNat (n - q₀)))
        (LinearMap.ker (H_dR_pullback hω hY hY (Int.ofNat q₀) - lam • LinearMap.id)).subtype)
  kunneth_bi_eigenspace_collapse : ∀ {K : Type u} [Field K] {X Y P : Scheme.{u}}
    [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {sP : P ⟶ Spec (CommRingCat.of K)}
    (D : KProdData sX sY sP) (hX : Nonempty (FinAffineCover X))
    (hY : Nonempty (FinAffineCover Y)) (hP : Nonempty (FinAffineCover P))
    {ω σ : Y ⟶ Y} (hω : ω ≫ sY = sY) (hσ : σ ≫ sY = sY) (Hω Hσ : KProdHom D D),
    Hω.fX = 𝟙 X → Hω.fY = ω → Hσ.fX = 𝟙 X → Hσ.fY = σ →
    ∀ (lam mu : K) (n q₀ : ℕ) (hq₀ : q₀ ≤ n),
    (∀ q : ℕ, q ≠ q₀ →
      Subsingleton
        ↥(LinearMap.ker (H_dR_pullback hω hY hY (Int.ofNat q) - lam • LinearMap.id) ⊓
          LinearMap.ker (H_dR_pullback hσ hY hY (Int.ofNat q) - mu • LinearMap.id))) →
    ∀ (z : H_dR sP hP (Int.ofNat n)),
    H_dR_pullback Hω.hP hP hP (Int.ofNat n) z = lam • z →
    H_dR_pullback Hσ.hP hP hP (Int.ofNat n) z = mu • z →
    (∀ (p q : ℕ) (h : p + q = n), q ≠ q₀ →
      HdRTensor.proj sX hX sY hY p q h ((H_dR_kunnethEquiv D hX hY hP n).symm z) = 0) ∧
    HdRTensor.proj sX hX sY hY (n - q₀) q₀ (by omega) ((H_dR_kunnethEquiv D hX hY hP n).symm z) ∈
      LinearMap.range (TensorProduct.map
        (LinearMap.id : H_dR sX hX (Int.ofNat (n - q₀)) →ₗ[K] H_dR sX hX (Int.ofNat (n - q₀)))
        (LinearMap.ker (H_dR_pullback hω hY hY (Int.ofNat q₀) - lam • LinearMap.id) ⊓
          LinearMap.ker (H_dR_pullback hσ hY hY (Int.ofNat q₀) - mu • LinearMap.id)).subtype)

end HodgeComputer.CechDeRham


