-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Claimed50.P04.coadjoint_description
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:53:38.902313+00:00
-- url     : https://prove2.me/submissions/3eecee0c-f165-4f04-b7f6-a54c4ccf97b0

import Definitions.hex_be.hex_ad.Def_QAlgorithms_Papers_Independent_Claimed50_P04

noncomputable section

open Set

attribute [local instance 100] LieRing.ofAssociativeRing

open QAlgorithms.Papers.Independent.Frontier30.P26
  (Invariant LieAdmissible ClosedCone CompactlyEmbedded CompactCartan Hermitian bracketSpan
    TubeType)

open QAlgorithms.Papers.Independent.Claimed50.P04

attribute [local instance] QAlgorithms.Papers.Independent.Claimed50.P04.lieNormedGroup

attribute [local instance] QAlgorithms.Papers.Independent.Claimed50.P04.lieNormedSpace

namespace H46

variable {G : Type*} [LieRing G] [LieAlgebra ℝ G] [FiniteDimensional ℝ G]

theorem cenR (c : G) (hc : c ∈ LieAlgebra.center ℝ G) (x : G) : ⁅x, c⁆ = 0 :=
  (LieModule.mem_maxTrivSubmodule ℝ G G c).mp hc x

theorem cenL (c : G) (hc : c ∈ LieAlgebra.center ℝ G) (x : G) : ⁅c, x⁆ = 0 := by
  rw [← lie_skew, cenR c hc x, neg_zero]

theorem coords_sum (P : SpindlerPresentation (G := G)) (v : P.V) (z : LieAlgebra.center ℝ G)
    (l : P.L) : P.coordinates ((v : G) + (z : G) + (l : G)) = (v, z, l) := by
  obtain ⟨g, hg⟩ := P.coordinates.surjective (v, z, l)
  have h := P.reconstruct g
  rw [hg] at h
  simp only at h
  rw [h, hg]

/-- the central functional extended by zero -/
def phi (P : SpindlerPresentation (G := G)) (f : (LieAlgebra.center ℝ G) →ₗ[ℝ] ℝ) : G →ₗ[ℝ] ℝ :=
  f.comp ((LinearMap.fst ℝ _ _).comp ((LinearMap.snd ℝ _ _).comp P.coordinates.toLinearMap))

variable (P : SpindlerPresentation (G := G)) (f : (LieAlgebra.center ℝ G) →ₗ[ℝ] ℝ)

theorem phi_apply (x : G) : phi P f x = f (spindlerCentralCoordinate P x) := rfl

theorem phi_V (v : G) (hv : v ∈ P.V) : phi P f v = 0 := by
  have h := coords_sum P ⟨v, hv⟩ 0 0
  simp only [ZeroMemClass.coe_zero, add_zero] at h
  simp [phi, h]

theorem phi_L (l : G) (hl : l ∈ P.L) : phi P f l = 0 := by
  have h := coords_sum P 0 0 ⟨l, hl⟩
  simp only [ZeroMemClass.coe_zero, zero_add] at h
  simp [phi, h]

theorem phi_Z (c : G) (hc : c ∈ LieAlgebra.center ℝ G) : phi P f c = f ⟨c, hc⟩ := by
  have h := coords_sum P 0 ⟨c, hc⟩ 0
  simp only [ZeroMemClass.coe_zero, zero_add, add_zero] at h
  simp [phi, h]

theorem decomp (x : G) : ∃ v ∈ P.V, ∃ z ∈ LieAlgebra.center ℝ G, ∃ l ∈ P.L, x = v + z + l :=
  ⟨_, (P.coordinates x).1.2, _, (P.coordinates x).2.1.2, _, (P.coordinates x).2.2.2,
    (P.reconstruct x).symm⟩

theorem VV (a b : G) (ha : a ∈ P.V) (hb : b ∈ P.V) : ⁅a, b⁆ ∈ LieAlgebra.center ℝ G :=
  P.vv_central ⟨a, ha⟩ ⟨b, hb⟩

theorem LV (l a : G) (hl : l ∈ P.L) (ha : a ∈ P.V) : ⁅l, a⁆ ∈ P.V :=
  P.lv_stable ⟨l, hl⟩ ⟨a, ha⟩

theorem phi_lie_L (l X : G) (hl : l ∈ P.L) : phi P f ⁅l, X⁆ = 0 := by
  obtain ⟨v, hv, z, hz, m, hm, rfl⟩ := decomp P X
  rw [lie_add, lie_add, cenR z hz, map_add, map_add, map_zero,
    phi_V P f _ (LV P l v hl hv), phi_L P f _ (P.L.lie_mem hl hm)]
  simp

/-- [a, X] ∈ V + Z for a ∈ V -/
theorem V_lie (a X : G) (ha : a ∈ P.V) :
    ∃ v ∈ P.V, ∃ c ∈ LieAlgebra.center ℝ G, ⁅a, X⁆ = v + c := by
  obtain ⟨v, hv, z, hz, m, hm, rfl⟩ := decomp P X
  refine ⟨-⁅m, a⁆, P.V.neg_mem (LV P m a hm ha), ⁅a, v⁆, VV P a v ha hv, ?_⟩
  rw [lie_add, lie_add, cenR z hz, ← lie_skew a m]
  abel

theorem VV_lie (a b X : G) (ha : a ∈ P.V) (hb : b ∈ P.V) :
    ⁅a, ⁅b, X⁆⁆ ∈ LieAlgebra.center ℝ G := by
  obtain ⟨v, hv, c, hc, h⟩ := V_lie P b X hb
  rw [h, lie_add, cenR c hc, add_zero]
  exact VV P a v ha hv

def Kf (y a' a X : G) : G :=
  ⁅y, X⁆ - (⁅a', X⁆ + ⁅a, ⁅y, X⁆⁆) +
    (1 / 2 : ℝ) • (⁅a', ⁅a, X⁆⁆ + ⁅a, ⁅a', X⁆⁆ + ⁅a, ⁅a, ⁅y, X⁆⁆⁆)

theorem Kf_add (y1 y2 a1 a2 a X : G) :
    Kf (y1 + y2) (a1 + a2) a X = Kf y1 a1 a X + Kf y2 a2 a X := by
  simp only [Kf, add_lie, lie_add]
  module

theorem Kf_Z (z a X : G) (hz : z ∈ LieAlgebra.center ℝ G) : Kf z 0 a X = 0 := by
  simp [Kf, cenL z hz]

theorem Kf_V (b a X : G) (ha : a ∈ P.V) (hb : b ∈ P.V) : Kf b b a X = 0 := by
  have h1 : ⁅a, ⁅a, ⁅b, X⁆⁆⁆ = 0 := cenR _ (VV_lie P a b X ha hb) a
  have h2 : ⁅b, ⁅a, X⁆⁆ = ⁅⁅b, a⁆, X⁆ + ⁅a, ⁅b, X⁆⁆ := leibniz_lie b a X
  have h3 : ⁅⁅b, a⁆, X⁆ = 0 := cenL _ (VV P b a hb ha) X
  simp only [Kf, h1, h2, h3]
  module

theorem phi_Kf_L (l a X : G) (ha : a ∈ P.V) (hl : l ∈ P.L) :
    phi P f (Kf l ⁅l, a⁆ a X) = 0 := by
  have hw : ⁅l, a⁆ ∈ P.V := LV P l a hl ha
  have e1 : ⁅a, ⁅l, X⁆⁆ = -⁅⁅l, a⁆, X⁆ + ⁅l, ⁅a, X⁆⁆ := by
    rw [leibniz_lie a l X, ← lie_skew l a, neg_lie, neg_neg]
  have e2 : ⁅a, ⁅⁅l, a⁆, X⁆⁆ = ⁅⁅l, a⁆, ⁅a, X⁆⁆ := by
    rw [leibniz_lie a ⁅l, a⁆ X, cenL _ (VV P a _ ha hw) X, zero_add]
  have e3 : ⁅a, ⁅l, ⁅a, X⁆⁆⁆ = -⁅⁅l, a⁆, ⁅a, X⁆⁆ := by
    rw [leibniz_lie a l ⁅a, X⁆, cenR _ (VV_lie P a a X ha ha) l, add_zero, ← lie_skew l a,
      neg_lie, neg_neg]
  have e : Kf l ⁅l, a⁆ a X = ⁅l, X⁆ - ⁅l, ⁅a, X⁆⁆ := by
    simp only [Kf, e1, lie_add, lie_neg, e2, e3]
    module
  rw [e, map_sub, phi_lie_L P f l X hl, phi_lie_L P f l _ hl, sub_zero]

def qq (a X : G) : ℝ :=
  phi P f X - phi P f ⁅a, X⁆ + (1 / 2 : ℝ) * phi P f ⁅a, ⁅a, X⁆⁆


/-! analytic part -/

theorem hasDerivAt_lin {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (L : F →ₗ[ℝ] F') {u : ℝ → F} {u' : F} {t : ℝ}
    (hu : HasDerivAt u u' t) : HasDerivAt (fun s => L (u s)) (L u') t :=
  (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt t hu

def brL : G →L[ℝ] G →L[ℝ] G :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := G) (F' := G)).toLinearMap ∘ₗ
      (LieAlgebra.ad ℝ G : G →ₗ[ℝ] Module.End ℝ G))

theorem brL_apply (u v : G) : brL u v = ⁅u, v⁆ := by
  simp [brL]

theorem hasDerivAt_lie {u v : ℝ → G} {u' v' : G} {t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s => ⁅u s, v s⁆) (⁅u', v t⁆ + ⁅u t, v'⁆) t := by
  have h1 : HasDerivAt (fun s => brL (u s)) (brL u') t :=
    (brL (G := G)).hasFDerivAt.comp_hasDerivAt t hu
  have h2 := h1.clm_apply hv
  simpa [brL_apply] using h2

theorem key (y b z l : G) (hb : b ∈ P.V) (hz : z ∈ LieAlgebra.center ℝ G) (hl : l ∈ P.L)
    (hy : y = b + z + l) (a X : ℝ → G) (haV : ∀ t, a t ∈ P.V)
    (ha : ∀ t, HasDerivAt a (b + ⁅l, a t⁆) t) (hX : ∀ t, HasDerivAt X ⁅y, X t⁆ t) :
    qq P f (a 0) (X 0) = qq P f (a 1) (X 1) := by
  have hd : ∀ t, HasDerivAt (fun s => qq P f (a s) (X s)) 0 t := by
    intro t
    have d1 := hasDerivAt_lie (ha t) (hX t)
    have d2 := hasDerivAt_lie (ha t) d1
    have e1 := hasDerivAt_lin (phi P f) (hX t)
    have e2 := hasDerivAt_lin (phi P f) d1
    have e3 := hasDerivAt_lin (phi P f) d2
    have e := (e1.sub e2).add (e3.const_mul (1 / 2 : ℝ))
    have hK : phi P f (Kf y (b + ⁅l, a t⁆) (a t) (X t)) = 0 := by
      have : Kf y (b + ⁅l, a t⁆) (a t) (X t) =
          Kf b b (a t) (X t) + Kf z 0 (a t) (X t) + Kf l ⁅l, a t⁆ (a t) (X t) := by
        rw [← Kf_add, ← Kf_add, hy, add_zero]
      rw [this, Kf_V P b _ _ (haV t) hb, Kf_Z z _ _ hz, zero_add, zero_add,
        phi_Kf_L P f l _ _ (haV t) hl]
    rw [← hK]
    simp only [Kf, map_add, map_sub, map_smul, smul_eq_mul, add_assoc]
    simp only [lie_add, map_add] at e
    exact e
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) 0 1


theorem exp_curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (A : E →L[ℝ] E) (x0 : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • A) x0) (A (NormedSpace.exp (t • A) x0)) t := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) A t
  have h2 := h.clm_apply (hasDerivAt_const t x0)
  simpa using h2

theorem qq_eq (a : P.V) (x : G) : qq P f a x =
    (1 / 2 : ℝ) * f (spindlerBracket P (spindlerAction P (spindlerReductiveCoordinate P x) a) a) +
      f (spindlerBracket P (spindlerVectorCoordinate P x) a) +
      f (spindlerCentralCoordinate P x) := by
  have hx : x = (spindlerVectorCoordinate P x : G) + (spindlerCentralCoordinate P x : G) +
      (spindlerReductiveCoordinate P x : G) := (P.reconstruct x).symm
  generalize spindlerVectorCoordinate P x = v at hx ⊢
  generalize hz : spindlerCentralCoordinate P x = z at hx ⊢
  generalize spindlerReductiveCoordinate P x = l at hx ⊢
  have c1 : ⁅(a : G), (v : G)⁆ ∈ LieAlgebra.center ℝ G := P.vv_central a v
  have hla : ⁅(l : G), (a : G)⁆ ∈ P.V := P.lv_stable l a
  have c2 : ⁅(a : G), ⁅(l : G), (a : G)⁆⁆ ∈ LieAlgebra.center ℝ G := VV P _ _ a.2 hla
  have h1 : ⁅(a : G), x⁆ = ⁅(a : G), (v : G)⁆ + -⁅(l : G), (a : G)⁆ := by
    rw [hx, lie_add, lie_add, cenR _ z.2, add_zero, ← lie_skew (a : G) (l : G)]
  have h2 : ⁅(a : G), ⁅(a : G), x⁆⁆ = -⁅(a : G), ⁅(l : G), (a : G)⁆⁆ := by
    rw [h1, lie_add, cenR _ c1, zero_add, lie_neg]
  have k1 : spindlerBracket P v a = -⟨⁅(a : G), (v : G)⁆, c1⟩ := by
    apply Subtype.ext
    simp only [spindlerBracket, NegMemClass.coe_neg]
    rw [← lie_skew]
  have k2 : spindlerBracket P (spindlerAction P l a) a = -⟨⁅(a : G), ⁅(l : G), (a : G)⁆⁆, c2⟩ := by
    apply Subtype.ext
    simp only [spindlerBracket, NegMemClass.coe_neg]
    rw [← lie_skew]
    rfl
  have p0 : phi P f x = f z := by rw [phi_apply, hz]
  rw [qq, h2, h1, map_neg, map_add, map_neg, phi_V P f _ hla, phi_Z P f _ c1, phi_Z P f _ c2,
    k1, k2, map_neg, map_neg, p0]
  ring

theorem qq0 (X : G) : qq P f 0 X = f (spindlerCentralCoordinate P X) := by
  simp only [qq, zero_lie, map_zero, sub_zero, mul_zero, add_zero, phi_apply]

theorem Wq (x : G) : x ∈ Wf P f ↔ ∀ a ∈ P.V, 0 ≤ qq P f a x := by
  constructor
  · intro h a ha
    have := h ⟨a, ha⟩
    rw [qq_eq P f ⟨a, ha⟩ x]
    exact this
  · intro h a
    have := h a a.2
    rw [qq_eq P f a x] at this
    exact this

theorem affine_curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Λ : E →ₗ[ℝ] E) (b a : E) :
    ∃ c : ℝ → E, c 0 = a ∧ ∀ t, HasDerivAt c (b + Λ (c t)) t := by
  let Mlin : (E × ℝ) →ₗ[ℝ] (E × ℝ) :=
    LinearMap.prod (Λ ∘ₗ LinearMap.fst ℝ E ℝ + (LinearMap.snd ℝ E ℝ).smulRight b) 0
  let M : (E × ℝ) →L[ℝ] (E × ℝ) := LinearMap.toContinuousLinearMap Mlin
  let c : ℝ → E × ℝ := fun t => NormedSpace.exp (t • M) (a, (1 : ℝ))
  have hc : ∀ t, HasDerivAt c (M (c t)) t := fun t => exp_curve M _ t
  have c0 : c 0 = (a, (1 : ℝ)) := by
    simp [c, NormedSpace.exp_zero]
  have hs : ∀ t, (c t).2 = 1 := by
    have d : ∀ t, HasDerivAt (fun s => (c s).2) 0 t := by
      intro t
      have := hasDerivAt_lin (LinearMap.snd ℝ E ℝ) (hc t)
      simpa [M, Mlin] using this
    intro t
    have := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) t 0
    rw [show (c t).2 = (c 0).2 from this, c0]
  refine ⟨fun t => (c t).1, by simp [c0], fun t => ?_⟩
  have := hasDerivAt_lin (LinearMap.fst ℝ E ℝ) (hc t)
  have e : (LinearMap.fst ℝ E ℝ) (M (c t)) = b + Λ (c t).1 := by
    simp [M, Mlin, hs t, add_comm]
  rw [e] at this
  exact this

theorem affine_curve_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (S : Submodule ℝ E)
    (Λ : E →ₗ[ℝ] E) (hΛ : ∀ v ∈ S, Λ v ∈ S) (b a : E) (hb : b ∈ S) (ha : a ∈ S) :
    ∃ c : ℝ → E, c 0 = a ∧ (∀ t, c t ∈ S) ∧ ∀ t, HasDerivAt c (b + Λ (c t)) t := by
  obtain ⟨c, c0, hc⟩ := affine_curve (Λ.restrict hΛ) ⟨b, hb⟩ ⟨a, ha⟩
  refine ⟨fun t => (c t : E), by simp [c0], fun t => (c t).2, fun t => ?_⟩
  exact hasDerivAt_lin S.subtype (hc t)

theorem inv (x : G) (hx : ∀ a ∈ P.V, 0 ≤ qq P f a x) (y : G) :
    ∀ a ∈ P.V, 0 ≤ qq P f a
      (NormedSpace.exp (LinearMap.toContinuousLinearMap (LieAlgebra.ad ℝ G y)) x) := by
  intro a haV
  obtain ⟨b, hb, z, hz, l, hl, hy⟩ := decomp P y
  obtain ⟨c, c0, hcV, hc⟩ := affine_curve_sub P.V (-(LieAlgebra.ad ℝ G l))
    (fun v hv => by simpa using P.V.neg_mem (LV P l v hl hv)) (-b) a (P.V.neg_mem hb) haV
  let ac : ℝ → G := fun t => c (1 - t)
  have hac : ∀ t, HasDerivAt ac (b + ⁅l, ac t⁆) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have h2 := (hc (1 - t)).scomp t h1
    have e : (-1 : ℝ) • (-b + (-(LieAlgebra.ad ℝ G l)) (c (1 - t))) = b + ⁅l, ac t⁆ := by
      simp [ac]
    rw [e] at h2
    exact h2
  let A : G →L[ℝ] G := LinearMap.toContinuousLinearMap (LieAlgebra.ad ℝ G y)
  let Xc : ℝ → G := fun t => NormedSpace.exp (t • A) x
  have hXc : ∀ t, HasDerivAt Xc ⁅y, Xc t⁆ t := by
    intro t
    have e : ⁅y, Xc t⁆ = A (Xc t) := by simp [A]
    rw [e]
    exact exp_curve A x t
  have hk := key P f y b z l hb hz hl hy ac Xc (fun t => hcV _) hac hXc
  have a1 : ac 1 = a := by simp [ac, c0]
  have x0 : Xc 0 = x := by simp [Xc, NormedSpace.exp_zero]
  have x1 : Xc 1 = NormedSpace.exp (LinearMap.toContinuousLinearMap (LieAlgebra.ad ℝ G y)) x := by
    simp [Xc, A]
  rw [a1, x0, x1] at hk
  rw [← hk]
  exact hx _ (hcV _)

end H46

open H46 in
theorem solution {G : Type*} [LieRing G] [LieAlgebra ℝ G] [FiniteDimensional ℝ G]
    (ha : LieAdmissible (G := G))
    (P : SpindlerPresentation (G := G))
    (f : (LieAlgebra.center ℝ G) →ₗ[ℝ] ℝ) (hf : ScalarConvex P f) :
    Wf P f = CoadjointDual P f := by
  ext x
  constructor
  · intro hx ys
    have hx' := (Wq P f x).mp hx
    have hall : ∀ ys : List G, ∀ a ∈ P.V, 0 ≤ qq P f a
        (QAlgorithms.Papers.Independent.Frontier30.P26.innerWord ys x) := by
      intro ys
      induction ys with
      | nil => simpa [QAlgorithms.Papers.Independent.Frontier30.P26.innerWord] using hx'
      | cons y ys ih => exact inv P f _ ih y
    have h0 := hall ys 0 P.V.zero_mem
    rw [qq0] at h0
    exact h0
  · intro hx
    rw [Wq]
    intro a haV
    let A' : G →L[ℝ] G := LinearMap.toContinuousLinearMap (LieAlgebra.ad ℝ G (-a))
    let Xc : ℝ → G := fun t => NormedSpace.exp (t • A') x
    let ac : ℝ → G := fun t => a + t • (-a)
    have hXc : ∀ t, HasDerivAt Xc ⁅-a, Xc t⁆ t := by
      intro t
      have e : ⁅-a, Xc t⁆ = A' (Xc t) := by simp [A']
      rw [e]
      exact exp_curve A' x t
    have hac : ∀ t, HasDerivAt ac (-a + ⁅(0 : G), ac t⁆) t := by
      intro t
      have := ((hasDerivAt_id t).smul_const (-a)).const_add a
      simpa [ac] using this
    have hk := key P f (-a) (-a) 0 0 (P.V.neg_mem haV) (LieAlgebra.center ℝ G).zero_mem
      P.L.zero_mem (by simp) ac Xc
      (fun t => P.V.add_mem haV (P.V.smul_mem _ (P.V.neg_mem haV))) hac hXc
    have a0 : ac 0 = a := by simp [ac]
    have a1 : ac 1 = 0 := by simp [ac]
    have x0 : Xc 0 = x := by simp [Xc, NormedSpace.exp_zero]
    rw [a0, a1, x0] at hk
    rw [hk]
    have h := hx [-a]
    rw [qq0]
    simpa [phi_apply, Xc, A', QAlgorithms.Papers.Independent.Frontier30.P26.innerWord] using h
