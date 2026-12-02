-- Prove2me | solution 1 for SymCircMM.theorem_3_3_frobenius_reciprocity
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T00:57:48.172774+00:00
-- url     : https://prove2.me/submissions/bc0646d6-d070-4e41-b1f6-c3dadff9ff65

import Mathlib
import Definitions.hex_af.hex_d8.Def_SymCircMM_indRep

section
open scoped Classical

set_option autoImplicit false

namespace SymCircMM.Dev.F33

open SymCircMM

section
variable {G : Type} [Group G] {H : Subgroup G} (T : LeftTransversal H) {F W : Type} [Field F]
  [AddCommGroup W] [Module F W] (ρW : Representation F H W)

theorem iota_apply (w : W) : indIota (F := F) H w = (Pi.single (QuotientGroup.mk 1 : G ⧸ H) w : G ⧸ H → W) := by
  simp [indIota]

theorem ind_apply (g : G) (f : G ⧸ H → W) (s : G ⧸ H) :
    indRep H T ρW g f s = ρW (T.cocycle g s) (f (g⁻¹ • s)) := rfl

theorem ind_iota (h : H) (w : W) :
    indRep H T ρW (h : G) (indIota (F := F) H w) = indIota (F := F) H (ρW h w) := by
  funext s
  rw [ind_apply, iota_apply, iota_apply]
  have key : ((h : G)⁻¹ • s = (QuotientGroup.mk 1 : G ⧸ H)) ↔ s = QuotientGroup.mk 1 := by
    constructor
    · intro hs
      rw [inv_smul_eq_iff] at hs
      rw [hs]
      show (QuotientGroup.mk ((h : G) * 1) : G ⧸ H) = _
      rw [QuotientGroup.eq]; simp
    · intro hs
      rw [hs]
      show (QuotientGroup.mk ((h : G)⁻¹ * 1) : G ⧸ H) = _
      rw [QuotientGroup.eq]; simp
  by_cases hs : s = QuotientGroup.mk 1
  · subst hs
    have e1 : (h : G)⁻¹ • (QuotientGroup.mk 1 : G ⧸ H) = QuotientGroup.mk 1 := key.2 rfl
    rw [e1]
    simp only [Pi.single_eq_same]
    congr 1
    have : T.cocycle (h : G) (QuotientGroup.mk 1) = h := by
      apply Subtype.ext
      simp [LeftTransversal.cocycle, T.t_one, e1]
    rw [this]
  · have : ¬ ((h : G)⁻¹ • s = (QuotientGroup.mk 1 : G ⧸ H)) := fun hh => hs (key.1 hh)
    rw [Pi.single_eq_of_ne this, Pi.single_eq_of_ne hs]
    simp

theorem ind_single (q : G ⧸ H) (w : W) :
    indRep H T ρW (T.t q) (indIota (F := F) H w) = (Pi.single q w : G ⧸ H → W) := by
  funext s
  rw [ind_apply, iota_apply]
  have hq : (T.t q) • (QuotientGroup.mk 1 : G ⧸ H) = q := by
    show (QuotientGroup.mk (T.t q * 1) : G ⧸ H) = q
    simpa using T.mk_t q
  by_cases hs : s = q
  · subst hs
    have e1 : (T.t s)⁻¹ • s = (QuotientGroup.mk 1 : G ⧸ H) := by
      rw [inv_smul_eq_iff]; exact hq.symm
    rw [e1, Pi.single_eq_same, Pi.single_eq_same]
    have : T.cocycle (T.t s) s = 1 := by
      apply Subtype.ext
      simp [LeftTransversal.cocycle, e1, T.t_one]
    rw [this]; simp
  · have : ¬ ((T.t q)⁻¹ • s = (QuotientGroup.mk 1 : G ⧸ H)) := by
      intro hh
      rw [inv_smul_eq_iff, hq] at hh
      exact hs hh
    rw [Pi.single_eq_of_ne this, Pi.single_eq_of_ne hs]
    simp
end

section
variable {G : Type} [Group G] (H : Subgroup G) (T : LeftTransversal H) {F W U : Type} [Field F]
  [AddCommGroup W] [Module F W] [AddCommGroup U] [Module F U]
  (ρW : Representation F H W) (ρU : Representation F G U)

/-- restriction map -/
noncomputable def resLin : Representation.IntertwiningMap (indRep H T ρW) ρU →ₗ[F]
    Representation.IntertwiningMap ρW (ρU.comp H.subtype) where
  toFun Φ :=
    { toLinearMap := Φ.toLinearMap ∘ₗ indIota (F := F) H
      isIntertwining' := fun h => by
        ext w
        simp only [LinearMap.coe_comp, Function.comp_apply]
        have := LinearMap.congr_fun (Φ.isIntertwining' (h : G)) (indIota (F := F) H w)
        simp only [LinearMap.comp_apply] at this
        rw [ind_iota T ρW h w] at this
        simpa using this }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Fintype (G ⧸ H)]

noncomputable def indFun (ψ : Representation.IntertwiningMap ρW (ρU.comp H.subtype)) :
    (G ⧸ H → W) →ₗ[F] U :=
  ∑ q : G ⧸ H, (ρU (T.t q)).comp (ψ.toLinearMap.comp (LinearMap.proj q))

theorem indFun_apply (ψ : Representation.IntertwiningMap ρW (ρU.comp H.subtype))
    (f : G ⧸ H → W) :
    indFun H T ρW ρU ψ f = ∑ q : G ⧸ H, ρU (T.t q) (ψ (f q)) := by
  unfold indFun
  simp only [LinearMap.sum_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_proj,
    Function.eval]
  rfl


theorem indFun_intertwine (ψ : Representation.IntertwiningMap ρW (ρU.comp H.subtype)) (g : G)
    (f : G ⧸ H → W) :
    indFun H T ρW ρU ψ (indRep H T ρW g f) = ρU g (indFun H T ρW ρU ψ f) := by
  rw [indFun_apply, indFun_apply, map_sum]
  rw [← Equiv.sum_comp (MulAction.toPerm (g⁻¹) : Equiv.Perm (G ⧸ H))
    (fun r => ρU g (ρU (T.t r) (ψ (f r))))]
  apply Finset.sum_congr rfl
  intro s _
  simp only [MulAction.toPerm_apply]
  rw [ind_apply]
  have h1 := LinearMap.congr_fun (ψ.isIntertwining' (T.cocycle g s)) (f (g⁻¹ • s))
  simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, LinearMap.comp_apply] at h1
  have h2 : ψ ((ρW (T.cocycle g s)) (f (g⁻¹ • s))) =
      ρU (T.cocycle g s : G) (ψ (f (g⁻¹ • s))) := h1
  rw [h2, ← Module.End.mul_apply, ← map_mul]
  have : T.t s * ((T.cocycle g s : H) : G) = g * T.t (g⁻¹ • s) := by
    simp [LeftTransversal.cocycle, ← mul_assoc]
  rw [this, map_mul]
  rfl

noncomputable def indLin : Representation.IntertwiningMap ρW (ρU.comp H.subtype) →ₗ[F]
    Representation.IntertwiningMap (indRep H T ρW) ρU where
  toFun ψ :=
    { toLinearMap := indFun H T ρW ρU ψ
      isIntertwining' := fun g => by
        exact LinearMap.ext fun f => indFun_intertwine H T ρW ρU ψ g f }
  map_add' ψ₁ ψ₂ := by
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro f
    show indFun H T ρW ρU (ψ₁ + ψ₂) f = indFun H T ρW ρU ψ₁ f + indFun H T ρW ρU ψ₂ f
    simp only [indFun_apply, ← Finset.sum_add_distrib, ← map_add]
    rfl
  map_smul' c ψ := by
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro f
    show indFun H T ρW ρU (c • ψ) f = c • indFun H T ρW ρU ψ f
    simp only [indFun_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [← map_smul]
    rfl

theorem ind_symm_single (ψ : Representation.IntertwiningMap ρW (ρU.comp H.subtype))
    (q : G ⧸ H) (w : W) :
    indLin H T ρW ρU ψ (Pi.single q w) = ρU (T.t q) (ψ w) := by
  show indFun H T ρW ρU ψ _ = _
  rw [indFun_apply, Finset.sum_eq_single q]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · simp

theorem res_ind (ψ : Representation.IntertwiningMap ρW (ρU.comp H.subtype)) :
    resLin H T ρW ρU (indLin H T ρW ρU ψ) = ψ := by
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro w
  show indLin H T ρW ρU ψ (indIota (F := F) H w) = ψ w
  rw [iota_apply, ind_symm_single, T.t_one]
  simp

theorem ind_res (Φ : Representation.IntertwiningMap (indRep H T ρW) ρU) :
    indLin H T ρW ρU (resLin H T ρW ρU Φ) = Φ := by
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  show indFun H T ρW ρU _ f = Φ f
  rw [indFun_apply]
  have hf : f = ∑ q : G ⧸ H, (Pi.single q (f q) : G ⧸ H → W) := by
    funext s
    rw [Finset.sum_apply, Finset.sum_eq_single s]
    · simp
    · intro b _ hb
      simp [Pi.single_eq_of_ne' hb]
    · simp
  conv_rhs => rw [hf]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [← ind_single T ρW q (f q)]
  exact (LinearMap.congr_fun (Φ.isIntertwining' (T.t q)) (indIota (F := F) H (f q))).symm ▸ rfl

end

end SymCircMM.Dev.F33

namespace SymCircMM

theorem chk_theorem_3_3_frobenius_reciprocity {G : Type} [Group G] (H : Subgroup G) [H.FiniteIndex]
    (T : LeftTransversal H) {F W U : Type} [Field F] [AddCommGroup W] [Module F W]
    [AddCommGroup U] [Module F U] (ρW : Representation F H W) (ρU : Representation F G U) :
    ∃ e : Representation.IntertwiningMap (indRep H T ρW) ρU ≃ₗ[F]
        Representation.IntertwiningMap ρW (ρU.comp H.subtype),
      (∀ Φ, (e Φ).toLinearMap = Φ.toLinearMap ∘ₗ indIota (F := F) H) ∧
      (∀ ψ (q : G ⧸ H) (w : W), e.symm ψ (Pi.single q w) = ρU (T.t q) (ψ w)) := by
  haveI : Fintype (G ⧸ H) := Fintype.ofFinite _
  let e : Representation.IntertwiningMap (indRep H T ρW) ρU ≃ₗ[F]
      Representation.IntertwiningMap ρW (ρU.comp H.subtype) :=
    LinearEquiv.ofLinearMap (Dev.F33.resLin H T ρW ρU) (Dev.F33.indLin H T ρW ρU)
      (LinearMap.ext (Dev.F33.res_ind H T ρW ρU)) (LinearMap.ext (Dev.F33.ind_res H T ρW ρU))
  refine ⟨e, fun Φ => rfl, fun ψ q w => ?_⟩
  exact Dev.F33.ind_symm_single H T ρW ρU ψ q w

end SymCircMM
end

theorem solution : type_of% @SymCircMM.chk_theorem_3_3_frobenius_reciprocity := @SymCircMM.chk_theorem_3_3_frobenius_reciprocity
