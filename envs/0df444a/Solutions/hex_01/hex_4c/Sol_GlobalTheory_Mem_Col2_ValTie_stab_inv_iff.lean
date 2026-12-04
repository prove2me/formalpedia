-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.ValTie.stab_inv_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:04:13.930023+00:00
-- url     : https://prove2.me/submissions/b122433d-a7b7-44d0-848e-293cfd203ac8

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_2e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevOkTwists
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtUHInjective
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_64.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBasisAtOfIsLocBasis
import Definitions.hex_1a.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPointOfRationalUnitaryAdelicMul
import Definitions.hex_d4.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianChartComplexRationalIntegralForms
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_ed.hex_de.Thm_GlobalTheory_Mem_Col2_trFr_apply
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_e2.hex_86.Thm_GlobalTheory_ThetaConj_IsLat_conj
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.ValTie
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.L2.Forms Formalism.BasicNotions
open scoped TensorProduct
open Formalism.L2.Col Formalism.L2.DIV
variable {E K ι : Type} [Field E] [NumberField E] [StarRing E] [Field K] [NumberField K] [StarRing K] [Fintype ι] {n : ℕ}
  (S : GStep E K n) (emb : ι → E →+* K) (σ : K →+* ℂ) (lam : ι → DomWeight n)
variable {F : Type} [Field F] [NumberField F] [Algebra F E] {sg : E →ₐ[F] E} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ}
  {bad : Set (HeightOneSpectrum (𝓞 F))}
omit [StarRing E] [NumberField K] [StarRing K]
namespace GlobalTheory.Mem.Col2.ValTie
theorem _root_.solution (c : S.Cl) (lev : StepLevel F E sg J T f bad) {e : ι → E →+* ℂ} (he : e = embAt σ emb)
    (y : GL (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) (st : S.Stab c → UJ (sg : E →+* E) J)
    (hst : ∀ s, (st s).1 = S.gam c.1 s.1)
    (hr : ∀ γ : UJ (sg : E →+* E) J, (∃ s, st s = γ) ↔
      bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ.1 ∈ lev.U.map (MulAut.conj y).toMonoidHom)
    (hchi : ∀ (s : S.Stab c) (κ : lev.U), y = bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) (S.gam c.1 s.1) * y * κ.1 →
      (lev.chi κ : ℂ) = σ (S.chr c.1 s.1 : Kˣ))
    (v : GlobalTheory.Mem.Col2.Fr emb σ n → ℂ) (p : Frames (gramC J e) → GlobalTheory.Mem.Col2.Fr emb σ n) (hp : ∀ z, (p z).1 = z.1) :
    (∀ g : S.Stab c, S.tr emb σ c.1 g.1 v = v) ↔ ∀ γ ∈ UJ (sg : E →+* E) J, ∀ κ : lev.U,
      y = bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ * y * κ.1 →
      ∀ z z' : Frames (gramC J e), IsTr (atInf e γ) z' z → v (p z) = (lev.chi κ : ℂ) * v (p z') := by
  subst he
  constructor
  · intro h γ hγ κ hy z z' hz
    obtain ⟨s, hs⟩ := (hr ⟨γ, hγ⟩).2 (Subgroup.mem_map.2 ⟨κ.1⁻¹, inv_mem κ.2, by
      show y * κ.1⁻¹ * y⁻¹ = bc _ γ
      rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
      exact hy⟩)
    obtain rfl : γ = S.gam c.1 s.1 := (congrArg Subtype.val hs).symm.trans (hst s)
    have e1 : p z = frMul emb σ (S.gam c.1 s.1) (p z') := Subtype.ext (funext fun τ => by
      rw [hp, hz τ, ← hp z']
      rfl)
    rw [hchi s κ hy, ← congrFun (h s) (p z), GStep.tr, trFr_apply, e1, ← frMul_mul, inv_mul_cancel, frMul_one]
  · intro h s
    obtain ⟨κ, hκ, hy⟩ := Subgroup.mem_map.1 ((hr (st s)).1 ⟨s, rfl⟩)
    have hy' : y = bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) (S.gam c.1 s.1) * y * (⟨κ, hκ⟩⁻¹ : lev.U).1 := by
      rw [← hst, ← hy]
      show y = y * κ * y⁻¹ * y * κ⁻¹
      group
    funext z
    have hpz : ∀ z : GlobalTheory.Mem.Col2.Fr emb σ n, p ⟨z.1, z.2⟩ = z := fun z => Subtype.ext (hp _)
    have h1 := h _ (hst s ▸ (st s).2) _ hy' ⟨z.1, z.2⟩
      ⟨(frMul emb σ (S.gam c.1 s.1)⁻¹ z).1, (frMul emb σ (S.gam c.1 s.1)⁻¹ z).2⟩ (fun τ => by
        have h2 : frMul emb σ (S.gam c.1 s.1) (frMul emb σ (S.gam c.1 s.1)⁻¹ z) = z := by
          rw [← frMul_mul, mul_inv_cancel, frMul_one]
        exact (congrFun (congrArg Subtype.val h2) τ).symm)
    rw [hpz, hpz, hchi s _ hy'] at h1
    rw [GStep.tr, trFr_apply, ← h1]
end GlobalTheory.Mem.Col2.ValTie
