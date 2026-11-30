-- Prove2me | solution 1 for GlobalTheory.SplitHeckeLabel.exists_divisor_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:04:33.603526+00:00
-- url     : https://prove2.me/submissions/17ba3862-bd83-45b1-88c9-e0bef15ac6f3

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_50.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeElementaryDivisors
import Definitions.hex_2f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IrreducibleOfValued
import Definitions.hex_1e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoordLattice
import Theorems.hex_b8.hex_00.Thm_GlobalTheory_SplitHeckeLabel_evalV_singleV_same
import Theorems.hex_b2.hex_17.Thm_GlobalTheory_SplitHeckeLabel_singleV_mem_intAf
import Theorems.hex_5a.hex_d2.Thm_GlobalTheory_SplitHeckeLabel_one_mem_intAf
import Theorems.hex_64.hex_86.Thm_GlobalTheory_SplitHeckeLabel_tmul_mem_intA
import Theorems.hex_0e.hex_18.Thm_GlobalTheory_SplitHeckeLabel_mul_mem_intA
import Theorems.hex_00.hex_40.Thm_GlobalTheory_SplitHeckeLabel_smul_mem_latHat
import Theorems.hex_95.hex_c9.Thm_GlobalTheory_SplitHeckeLabel_exists_component
import Theorems.hex_1a.hex_be.Thm_GlobalTheory_SplitHeckeLabel_exists_local_lattice
import Theorems.hex_74.hex_75.Thm_GlobalTheory_SplitHeckeLabel_comp_mulVec
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_f2.hex_c3.Thm_GlobalTheory_DegreeOneUniformiser_exists_irreducible_eq
import Theorems.hex_3e.hex_db.Thm_GlobalTheory_LatticeMinuscule_lattice_elementary_divisors
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField Matrix Formalism.L2.Theta
  Formalism.IndefR.Mult
open scoped TensorProduct
open GlobalTheory GlobalTheory.SplitHeckeLabel
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation "𝔸" F => Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af F
namespace GlobalTheory.SplitHeckeLabel
theorem _root_.solution (h2 : Module.finrank F E = 2)
    (σ : E →ₐ[F] E) (hσ : ∀ e, σ (σ e) = e) (hf : ∀ e, σ e = e → ∃ f, algebraMap F E f = e)
    (v : HeightOneSpectrum (𝓞 F)) (e : (𝔸 F) ⊗[F] E) (α : 𝔸 F) (h1 : e * e = e) (h0 : e * sigR (𝔸 F) σ e = 0)
    (hs : e + sigR (𝔸 F) σ e = algebraMap (𝔸 F) _ α) (hv : evalV F v α = 1)
    (hw : ∀ w, w ≠ v → evalV F w α = 0) (P : HeightOneSpectrum (𝓞 E))
    (hP : ∀ x : 𝓞 E, x ≠ 0 → (x ∈ P.asIdeal ↔ e * inclR (𝔸 F) ((x : E)⁻¹) ∉ intA F E))
    (ϖ : 𝓞 E) (hϖ : ϖ ∈ P.asIdeal) (hϖ2 : ϖ ∉ P.asIdeal ^ 2) {n k : ℕ} (hk : k ≤ n)
    (L : Submodule (𝓞 E) (Fin n → E)) (hfg : L.FG) (hsp : Submodule.span E (L : Set (Fin n → E)) = ⊤)
    (m m' : Matrix (Fin n) (Fin n) ((𝔸 F) ⊗[F] E)) (hm : m * m' = 1)
    (hin : ∀ y ∈ latHat F E (L : Set (Fin n → E)), (fun a => e * m.mulVec y a) ∈ latHat F E (L : Set (Fin n → E)))
    (hout : ∀ y ∈ latHat F E (L : Set (Fin n → E)), ∃ z ∈ latHat F E (L : Set (Fin n → E)),
      (fun a => e * (inclR (𝔸 F) (ϖ : E) * y a)) = fun a => e * m.mulVec z a)
    (u u' : (𝔸 F) ⊗[F] E) (hu : u ∈ intA F E) (hu' : u' ∈ intA F E) (huu : e * u * u' = e)
    (hdet : e * m.det = e * inclR (𝔸 F) (ϖ : E) ^ k * u) (d : Fin n → ℤ)
    (hd : ∀ i, d i = if i.1 < n - k then 0 else -1) :
    ∃ B : Matrix (Fin n) (Fin n) ((𝔸 F) ⊗[F] E),
      (∀ z : Fin n → (𝔸 F) ⊗[F] E, (∀ i, z i ∈ intA F E) →
        (fun a => e * B.mulVec z a) ∈ latHat F E (L : Set (Fin n → E))) ∧
      (∀ y ∈ latHat F E (L : Set (Fin n → E)), ∃ z : Fin n → (𝔸 F) ⊗[F] E, (∀ i, z i ∈ intA F E) ∧
        (fun a => e * y a) = fun a => e * B.mulVec z a) ∧
      (∀ y ∈ latHat F E (L : Set (Fin n → E)), ∃ z : Fin n → (𝔸 F) ⊗[F] E, (∀ i, z i ∈ intA F E) ∧
        (fun a => e * m'.mulVec y a) = fun a => e * B.mulVec (fun i => inclR (𝔸 F) ((ϖ : E) ^ d i) * z i) a) ∧
      (∀ z : Fin n → (𝔸 F) ⊗[F] E, (∀ i, z i ∈ intA F E) → ∃ y ∈ latHat F E (L : Set (Fin n → E)),
        (fun a => e * m'.mulVec y a) = fun a => e * B.mulVec (fun i => inclR (𝔸 F) ((ϖ : E) ^ d i) * z i) a) := by
  classical
  obtain ⟨φ, hφ, hφa, hφe⟩ := exists_component h2 σ hσ hf v e α h1 h0 hs hv hw
  have he : e ∈ intA F E := by
    have := (hP 1 one_ne_zero).not.1 ((Ideal.ne_top_iff_one _).1 P.isPrime.ne_top)
    simpa using this
  have hφi : ∀ x ∈ intA F E, φ x ∈ v.adicCompletionIntegers F := fun x hx => hφe x (mul_mem_intA he hx)
  have hφv : ∀ x y : Fin n → (𝔸 F) ⊗[F] E, ((fun a => e * x a) = fun a => e * y a) ↔ φ ∘ x = φ ∘ y := fun x y => by
    simp only [funext_iff, hφ, Function.comp_apply]
  let s : Fv F v → (𝔸 F) ⊗[F] E := fun t => algebraMap (𝔸 F) _ (singleV F v t)
  have hs1 : ∀ t, φ (s t) = t := fun t => by rw [hφa, evalV_singleV_same]
  have hsi : ∀ t : v.adicCompletionIntegers F, s t ∈ intA F E := fun t =>
    tmul_mem_intA (singleV_mem_intAf v t) 1
  have hφe' : ∀ x, φ x ∈ v.adicCompletionIntegers F → e * x ∈ intA F E := fun x hx => by
    rw [(hφ x (s (φ x))).2 (hs1 _).symm]
    exact mul_mem_intA he (hsi ⟨_, hx⟩)
  have hφ1 : φ e = 1 := by rw [← map_one φ, ← hφ, h1, mul_one]
  set ψ : E →+* Fv F v := φ.comp (inclR (𝔸 F)) with hψ
  obtain ⟨π, hπ, hπϖ⟩ := GlobalTheory.DegreeOneUniformiser.exists_irreducible_eq F E v P ψ
    (fun a => by
      have : inclR (𝔸 F) (algebraMap F E a) = algebraMap (𝔸 F) ((𝔸 F) ⊗[F] E) (algebraMap F _ a) := by
        rw [← IsScalarTower.algebraMap_apply]
        exact (Algebra.TensorProduct.includeRight : E →ₐ[F] (𝔸 F) ⊗[F] E).commutes a
      rw [hψ, RingHom.comp_apply, this, hφa, AlgHom.commutes])
    (fun x => hφi _ (tmul_mem_intA one_mem_intAf x))
    (fun x hx => (hP x hx).trans (not_congr ⟨hφe _, hφe' _⟩)) ϖ hϖ hϖ2
  obtain ⟨Λ, hΛfg, hΛsp, hΛ⟩ := exists_local_lattice L hfg hsp v φ hφa hφi
  have hlat : ∀ x : Fin n → (𝔸 F) ⊗[F] E, φ ∘ x ∈ Λ → (fun a => e * x a) ∈ latHat F E (L : Set (Fin n → E)) :=
    fun x hx => by
      obtain ⟨y, hy, hxy⟩ := (hΛ _).1 hx
      rw [(hφv x y).2 hxy]
      exact smul_mem_latHat L he hy
  have huu' : φ u * φ u' = 1 := by
    have := congrArg φ huu
    rwa [map_mul, map_mul, hφ1, one_mul] at this
  let U : (v.adicCompletionIntegers F)ˣ :=
    ⟨⟨φ u, hφi u hu⟩, ⟨φ u', hφi u' hu'⟩, Subtype.ext huu', Subtype.ext ((mul_comm _ _).trans huu')⟩
  have hπ' : algebraMap (v.adicCompletionIntegers F) (Fv F v) π = ψ (ϖ : E) := hπϖ
  obtain ⟨B, hB1, hB2⟩ := GlobalTheory.LatticeMinuscule.lattice_elementary_divisors (v.adicCompletionIntegers F) (Fv F v) π hπ n k hk Λ hΛfg hΛsp
    (m.map φ) (m'.map φ) (by rw [← Matrix.map_mul, hm, Matrix.map_one _ (map_zero φ) (map_one φ)])
    (fun w hw => by
      obtain ⟨y, hy, rfl⟩ := (hΛ _).1 hw
      refine (hΛ _).2 ⟨_, hin y hy, ?_⟩
      rw [← comp_mulVec, ← hφv]
      funext a
      rw [← mul_assoc, h1])
    (fun w hw => by
      obtain ⟨y, hy, rfl⟩ := (hΛ _).1 hw
      obtain ⟨z, hz, hyz⟩ := hout y hy
      refine ⟨_, (hΛ _).2 ⟨z, hz, rfl⟩, ?_⟩
      rw [← comp_mulVec, ← (hφv _ _).1 hyz, hπ']
      funext a
      exact (map_mul φ _ _).symm)
    U (by
      have := congrArg φ hdet
      rw [map_mul, map_mul, map_mul, hφ1, one_mul, one_mul, map_pow, RingHom.map_det] at this
      rw [hπ']
      exact this)
  have hBφ : (B.map s).map φ = B := Matrix.ext fun i j => hs1 _
  have hz1 : ∀ z : Fin n → (𝔸 F) ⊗[F] E, φ ∘ (B.map s).mulVec z = B.mulVec (φ ∘ z) := fun z => by
    rw [comp_mulVec, hBφ]
  have hz2 : ∀ z : Fin n → (𝔸 F) ⊗[F] E, (φ ∘ fun i => inclR (𝔸 F) ((ϖ : E) ^ d i) * z i) = fun i =>
      algebraMap (v.adicCompletionIntegers F) (Fv F v) π ^ (if i.1 < n - k then (0 : ℤ) else -1) * φ (z i) :=
    fun z => funext fun i => by
      rw [hπ', ← hd, ← map_zpow₀]
      exact map_mul φ _ _
  refine ⟨B.map s, fun z hz => hlat _ ?_, fun y hy => ?_, fun y hy => ?_, fun z hz => ?_⟩
  · rw [hz1]
    exact (hB1 _).2 ⟨fun i => ⟨φ (z i), hφi _ (hz i)⟩, rfl⟩
  · obtain ⟨z, hz⟩ := (hB1 _).1 ((hΛ _).2 ⟨y, hy, rfl⟩)
    refine ⟨fun i => s (z i), fun i => hsi _, (hφv _ _).2 ?_⟩
    rw [hz1, hz]
    congr 1
    funext i
    exact (hs1 _).symm
  · obtain ⟨z, hz⟩ := (hB2 _).1 ⟨_, (hΛ _).2 ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨fun i => s (z i), fun i => hsi _, (hφv _ _).2 ?_⟩
    rw [hz1, comp_mulVec, hz, hz2]
    congr 1
    funext i
    rw [hs1]
    rfl
  · obtain ⟨x, hx, hxz⟩ := (hB2 _).2 ⟨fun i => ⟨φ (z i), hφi _ (hz i)⟩, rfl⟩
    obtain ⟨y, hy, rfl⟩ := (hΛ _).1 hx
    refine ⟨y, hy, (hφv _ _).2 ?_⟩
    rw [hz1, comp_mulVec, hz2, ← hxz]
    rfl
end GlobalTheory.SplitHeckeLabel
