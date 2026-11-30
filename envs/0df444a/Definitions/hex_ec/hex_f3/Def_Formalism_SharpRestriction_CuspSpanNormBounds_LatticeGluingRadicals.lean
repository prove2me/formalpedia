-- Prove2me | Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T06:38:17.393172+00:00
-- url     : https://prove2.me/theorems/ecf36f64-e304-40c1-b8a3-629bacb01488
-- title:
--   Lattice Gluing Radicals
-- statement:
--   Definitions and structural lemmas for Lattice Gluing Radicals, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LatticeGluingRadicals.lean

import Mathlib
import Definitions.hex_42.hex_45.Def_Formalism_GelfandTransference_HadamardGelfand_Hadamard
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_4e.hex_c6.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_e3.hex_58.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualOrthSum
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_d7.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobalAssemblyOfStatements
import Definitions.hex_cd.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GluingLemmasAndTheorems
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_95.hex_82.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JExistsNatSmulMemL
import Definitions.hex_09.hex_db.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MExistsNatSmulMem
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_43.hex_88.Thm_Formalism_HermitianLatticesTheory_dualBasic_mem_dual
import Theorems.hex_6d.hex_1a.Thm_Formalism_HermitianLatticesTheory_dualLattice
import Theorems.hex_fa.hex_f0.Thm_Formalism_HermitianLatticesTheory_dualOrthSum
import Theorems.hex_f9.hex_55.Thm_Formalism_HermitianLatticesTheory_locBasic_le_locS
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_72.hex_07.Thm_Formalism_MainNotions_LatticeGluingRadicals_a_exists_smul_memL
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
namespace Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module
section Gen
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
def StarConj (E : Type) [Field E] [StarRing E] : Prop :=
  ∀ (τ : E →+* ℂ) (x : E), τ (star x) = starRingEnd ℂ (τ x)
def PosX {T : E} (F : LFlag S r T) : Prop :=
  ∀ τ : E →+* ℂ, ∀ y ∈ orth S (Xplus F), y ∉ Xsp F → 0 < nrm S τ y
def U2 {T T' : E} (F : LFlag S r T) (F' : LFlag S r T') : Submodule E S.V := Xplus F ⊔ Xplus F'
def HU (Λ : Submodule (𝓞 E) S.V) {T T' : E} (F : LFlag S r T) (F' : LFlag S r T') : Prop :=
  UUE Λ F F' = U2 F F'
def HInd {T T' : E} (F : LFlag S r T) (F' : LFlag S r T') : Prop :=
  LinearIndependent E (Sum.elim (frame F) (frame F'))
def HNd {T T' : E} (F : LFlag S r T) (F' : LFlag S r T') : Prop :=
  U2 F F' ⊓ orth S (U2 F F') = ⊥
end Gen
end Formalism.MainNotions.LatticeGluingRadicals
end
noncomputable section
namespace Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module Matrix
section Gen
variable {E : Type} [Field E] [NumberField E] [StarRing E]
end Gen
section D7
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end D7
section Gen2
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
end Gen2
section Gen3
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
end Gen3
section D7b
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end D7b
end Formalism.MainNotions.LatticeGluingRadicals
end
noncomputable section
namespace Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module
section A
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
theorem a_exists_smul_mem (Λ : Submodule (𝓞 E) S.V) (hΛ : Submodule.IsLattice E Λ) (x : S.V) :
    ∃ c : 𝓞 E, c ≠ 0 ∧ c • x ∈ Λ := by
  first
  | exact Formalism.MainNotions.LatticeGluingRadicals.a_exists_smul_memL
  | (apply Formalism.MainNotions.LatticeGluingRadicals.a_exists_smul_memL <;> assumption)
  | (intros; apply Formalism.MainNotions.LatticeGluingRadicals.a_exists_smul_memL <;> assumption)
  | (intros; exact Formalism.MainNotions.LatticeGluingRadicals.a_exists_smul_memL ‹_› ‹_›)
theorem a_span_inf (Λ : Submodule (𝓞 E) S.V) (hΛ : Submodule.IsLattice E Λ) (U : Submodule E S.V) :
    Submodule.span E ((Λ ⊓ toO S U : Submodule (𝓞 E) S.V) : Set S.V) = U := by
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    exact hx.2
  · intro x hx
    obtain ⟨c, hc, hcx⟩ := a_exists_smul_mem Λ hΛ x
    have hc1 : algebraMap (𝓞 E) E c ≠ 0 := by simpa using hc
    have h1 : c • x ∈ (Λ ⊓ toO S U : Submodule (𝓞 E) S.V) :=
      ⟨hcx, (toO S U).smul_mem c hx⟩
    have h2 : x = (algebraMap (𝓞 E) E c)⁻¹ • (c • x) := by
      rw [← algebraMap_smul E c, smul_smul, inv_mul_cancel₀ hc1, one_smul]
    rw [h2]
    exact Submodule.smul_mem _ _ (Submodule.subset_span h1)
theorem a_span_sup (A B : Submodule (𝓞 E) S.V) :
    Submodule.span E ((A ⊔ B : Submodule (𝓞 E) S.V) : Set S.V) =
      Submodule.span E (A : Set S.V) ⊔ Submodule.span E (B : Set S.V) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.subset_span ha))
      (Submodule.mem_sup_right (Submodule.subset_span hb))
  · exact sup_le (Submodule.span_mono (by exact_mod_cast (le_sup_left : A ≤ A ⊔ B)))
      (Submodule.span_mono (by exact_mod_cast (le_sup_right : B ≤ A ⊔ B)))
theorem a_HU (Λ : Submodule (𝓞 E) S.V) (hΛ : Submodule.IsLattice E Λ) {T T' : E}
    (F : LFlag S r T) (F' : LFlag S r T') (hz : F.zt = F.fl.z) (hz' : F'.zt = F'.fl.z) :
    HU Λ F F' := by
  unfold HU UUE spanE UU U2 XLam
  rw [a_span_sup, a_span_sup, a_span_sup, a_span_inf Λ hΛ, a_span_inf Λ hΛ,
    Submodule.span_span_of_tower, Submodule.span_span_of_tower, hz, hz']
  simp only [Formalism.MainNotions.S.FlagG.Xplus]
  rw [sup_assoc]
theorem a_herm (x y : S.V) : S.hT y x = star (S.hT x y) := by
  exact (S.herm.eq x y).symm
end A
end Formalism.MainNotions.LatticeGluingRadicals
end
noncomputable section
namespace Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module
section B
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
def b_om {T T' : E} (F : LFlag S r T) (F' : LFlag S r T') : S.V :=
  ∑ b, (ZhatL F F').adjugate b (Fin.last r) • frame F' b
def normalLiftBaseVector {T T' : E} (F : LFlag S r T) (F' : LFlag S r T') : S.V :=
  (Dr1 F F' / T) • F.fl.z + b_om F F'
end B
end Formalism.MainNotions.LatticeGluingRadicals
end
noncomputable section
namespace Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end Formalism.MainNotions.LatticeGluingRadicals
end
noncomputable section
namespace Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def DetBBound (D : D7) (Λ : VanishingOnXAndXPlusGluing.LatS D) (g : ℕ) {T T' : ℕ} (F : VanishingOnXAndXPlusGluing.FlS D T) (F' F'' : VanishingOnXAndXPlusGluing.FlS D T')
    (β : (hS D).V ≃ₗ[D.host.E] (hS D).V) (W : Submodule D.host.E (hS D).V) : Prop :=
  (g : ℝ) ^ (2 * D.R.f * (s0 Λ F F' F'' β D.R.k - 1)) ≤
    4 ^ ((s0 Λ F F' F'' β D.R.k - 1) * D.R.f) *
      latDet (hS D) (Psi Λ F F' F'' β W (La Λ g F F')) *
      latDet (hS D) (Psi Λ F F' F'' β W (La Λ g F F''))
end Formalism.MainNotions.LatticeGluingRadicals
end
noncomputable section
namespace Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module
section Gen
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable (Λ : Submodule (𝓞 E) S.V) {T T' : E} (F : LFlag S r T) (F' : LFlag S r T')
end Gen
end Formalism.MainNotions.LatticeGluingRadicals
end
noncomputable section
namespace Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module
section Gen
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable (Λ : Submodule (𝓞 E) S.V) {T T' : E} (F : LFlag S r T) (F' : LFlag S r T') (g : ℕ)
theorem m_La_mem {x : S.V} (hx : x ∈ La Λ g F F') :
    x ∈ Hp Λ F F' ∧ x ∈ L0sub Λ F ∧ x ∈ L0sub Λ F' ∧ IotaRel Λ g F F' x := by
  unfold La at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hx
  | zero =>
    refine ⟨zero_mem _, zero_mem _, zero_mem _, 0, zero_mem _, by simp, 0, zero_mem _, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a1, a2, a3, l, hl, hxl, l', hl', hxl', hll⟩ := hx
    obtain ⟨b1, b2, b3, m, hm, hym, m', hm', hym', hmm⟩ := hy
    refine ⟨add_mem a1 b1, add_mem a2 b2, add_mem a3 b3, l + m, add_mem hl hm, ?_, l' + m',
      add_mem hl' hm', ?_, ?_⟩
    · rw [add_sub_add_comm]; exact add_mem hxl hym
    · rw [add_sub_add_comm]; exact add_mem hxl' hym'
    · rw [add_sub_add_comm]; exact add_mem hll hmm
  | smul c x _ hx =>
    obtain ⟨a1, a2, a3, l, hl, hxl, l', hl', hxl', hll⟩ := hx
    refine ⟨(toO S (Hp Λ F F')).smul_mem c a1, Submodule.smul_mem _ c a2, Submodule.smul_mem _ c a3,
      c • l, Submodule.smul_mem _ c hl, ?_, c • l', Submodule.smul_mem _ c hl', ?_, ?_⟩
    · rw [← smul_sub]; exact (toO S (Xsp F)).smul_mem c hxl
    · rw [← smul_sub]; exact (toO S (Xsp F')).smul_mem c hxl'
    · rw [← smul_sub]; exact Submodule.smul_mem _ c hll
def m_Tr : Submodule (𝓞 E) (S.V × S.V × S.V) :=
  (La Λ g F F').comap (LinearMap.fst (𝓞 E) S.V (S.V × S.V)) ⊓
  (Lrep Λ F).comap (LinearMap.fst (𝓞 E) S.V S.V ∘ₗ LinearMap.snd (𝓞 E) S.V (S.V × S.V)) ⊓
  (Lrep Λ F').comap (LinearMap.snd (𝓞 E) S.V S.V ∘ₗ LinearMap.snd (𝓞 E) S.V (S.V × S.V)) ⊓
  (toO S (Xsp F)).comap (LinearMap.fst (𝓞 E) S.V (S.V × S.V) -
    LinearMap.fst (𝓞 E) S.V S.V ∘ₗ LinearMap.snd (𝓞 E) S.V (S.V × S.V)) ⊓
  (toO S (Xsp F')).comap (LinearMap.fst (𝓞 E) S.V (S.V × S.V) -
    LinearMap.snd (𝓞 E) S.V S.V ∘ₗ LinearMap.snd (𝓞 E) S.V (S.V × S.V))
theorem m_mem_Tr {t : S.V × S.V × S.V} : t ∈ m_Tr Λ F F' g ↔
    t.1 ∈ La Λ g F F' ∧ t.2.1 ∈ Lrep Λ F ∧ t.2.2 ∈ Lrep Λ F' ∧ t.1 - t.2.1 ∈ Xsp F ∧
      t.1 - t.2.2 ∈ Xsp F' := by
  simp [m_Tr, Submodule.mem_inf, and_assoc]
variable {Λ F F' g}
theorem m_diff_mem (hX : Xsp F ≤ UUE Λ F F') (hX' : Xsp F' ≤ UUE Λ F F') {x l l' : S.V}
    (hl : l ∈ Lrep Λ F) (hl' : l' ∈ Lrep Λ F') (h : x - l ∈ Xsp F) (h' : x - l' ∈ Xsp F') :
    l - l' ∈ BLat Λ F F' := by
  refine ⟨sub_mem hl.1 hl'.1, ?_⟩
  have : l - l' = (x - l') - (x - l) := by abel
  show l - l' ∈ UUE Λ F F'
  rw [this]
  exact sub_mem (hX' h') (hX h)
def boundaryClassMap (hX : Xsp F ≤ UUE Λ F F') (hX' : Xsp F' ≤ UUE Λ F F') : m_Tr Λ F F' g →ₗ[𝓞 E] BQ Λ F F' :=
  ((UU Λ F F').comap (BLat Λ F F').subtype).mkQ ∘ₗ
    LinearMap.codRestrict (BLat Λ F F')
      ((LinearMap.fst (𝓞 E) S.V S.V ∘ₗ LinearMap.snd (𝓞 E) S.V (S.V × S.V) -
        LinearMap.snd (𝓞 E) S.V S.V ∘ₗ LinearMap.snd (𝓞 E) S.V (S.V × S.V)) ∘ₗ (m_Tr Λ F F' g).subtype)
      (fun t => by
        obtain ⟨-, h2, h3, h4, h5⟩ := (m_mem_Tr Λ F F' g).1 t.2
        exact m_diff_mem hX hX' h2 h3 h4 h5)
def m_pi : m_Tr Λ F F' g →ₗ[𝓞 E] La Λ g F F' :=
  LinearMap.codRestrict (La Λ g F F')
    (LinearMap.fst (𝓞 E) S.V (S.V × S.V) ∘ₗ (m_Tr Λ F F' g).subtype)
    (fun t => ((m_mem_Tr Λ F F' g).1 t.2).1)
theorem m_pi_surj : Function.Surjective (m_pi (Λ := Λ) (F := F) (F' := F') (g := g)) := by
  intro x
  obtain ⟨-, -, -, l, hl, hxl, l', hl', hxl', -⟩ := m_La_mem Λ F F' g x.2
  exact ⟨⟨(x, l, l'), (m_mem_Tr Λ F F' g).2 ⟨x.2, hl, hl', hxl, hxl'⟩⟩, rfl⟩
theorem m_ker_le (hX : Xsp F ≤ UUE Λ F F') (hX' : Xsp F' ≤ UUE Λ F F') :
    LinearMap.ker (m_pi (Λ := Λ) (F := F) (F' := F') (g := g)) ≤ LinearMap.ker (boundaryClassMap hX hX') := by
  intro t ht
  obtain ⟨-, h2, h3, h4, h5⟩ := (m_mem_Tr Λ F F' g).1 t.2
  have h0 : (t : S.V × S.V × S.V).1 = 0 := congrArg Subtype.val (LinearMap.mem_ker.1 ht)
  rw [h0, zero_sub] at h4 h5
  rw [LinearMap.mem_ker]
  show ((UU Λ F F').comap (BLat Λ F F').subtype).mkQ _ = 0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  show (t : S.V × S.V × S.V).2.1 - (t : S.V × S.V × S.V).2.2 ∈ UU Λ F F'
  have a1 : (t : S.V × S.V × S.V).2.1 ∈ XLam Λ F := ⟨h2.1, by simpa using (Xsp F).neg_mem h4⟩
  have a2 : (t : S.V × S.V × S.V).2.2 ∈ XLam Λ F' := ⟨h3.1, by simpa using (Xsp F').neg_mem h5⟩
  unfold UU
  refine sub_mem ?_ ?_
  · exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left a1))
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right a2)
def m_psi (hX : Xsp F ≤ UUE Λ F F') (hX' : Xsp F' ≤ UUE Λ F F') : La Λ g F F' →ₗ[𝓞 E] BQ Λ F F' :=
  (Submodule.liftQ _ (boundaryClassMap hX hX') (m_ker_le hX hX')) ∘ₗ
    ((m_pi (Λ := Λ) (F := F) (F' := F') (g := g)).quotKerEquivOfSurjective m_pi_surj).symm.toLinearMap
end Gen
end Formalism.MainNotions.LatticeGluingRadicals
end
noncomputable section
namespace Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module
section C
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {T T' : E}
theorem c_X_le_Xplus (F : LFlag S r T) : Xsp F ≤ Xplus F := le_sup_left
theorem c_z_mem_Xplus (F : LFlag S r T) : F.fl.z ∈ Xplus F :=
  (le_sup_right : Submodule.span E {F.fl.z} ≤ Xplus F) (Submodule.mem_span_singleton_self _)
variable (Λ : Submodule (𝓞 E) S.V) (g : ℕ)
section Pair
variable {Λ g}
variable {F : LFlag S r T} {F' F'' : LFlag S r T'} {β : S.V ≃ₗ[E] S.V}
end Pair
section A3
variable {Λ g}
variable {F : LFlag S r T} {F' F'' : LFlag S r T'} {β : S.V ≃ₗ[E] S.V}
end A3
section CS
variable {Λ g}
variable {F : LFlag S r T} {F' F'' : LFlag S r T'} {β : S.V ≃ₗ[E] S.V}
end CS
section Lat
variable {Λ g}
def c_Mv (Λ : Submodule (𝓞 E) S.V) (G G' : LFlag S r T') (γ : S.V ≃ₗ[E] S.V) : Prop :=
  (∀ x y, S.hT (γ x) (γ y) = S.hT x y) ∧ (∀ x ∈ Λ, γ x ∈ Λ) ∧ (∀ x ∈ Xsp G, γ x ∈ Xsp G') ∧
    (∀ x ∈ Xsp G', γ.symm x ∈ Xsp G) ∧ γ G.fl.z = G'.fl.z
variable {F : LFlag S r T} {F' F'' : LFlag S r T'} {β : S.V ≃ₗ[E] S.V}
end Lat
section GO
variable {Λ g}
variable {F : LFlag S r T} {F' F'' : LFlag S r T'} {β : S.V ≃ₗ[E] S.V}
end GO
section Rank
variable {Λ g}
variable {F : LFlag S r T} {F' F'' : LFlag S r T'} {β : S.V ≃ₗ[E] S.V}
end Rank
section Rank2
variable {Λ g}
variable {F : LFlag S r T} {F' F'' : LFlag S r T'} {β : S.V ≃ₗ[E] S.V}
end Rank2
section Rad
end Rad
section Rad2
variable {Λ g}
variable {F : LFlag S r T} {F' F'' : LFlag S r T'} {β : S.V ≃ₗ[E] S.V}
end Rad2
end C
section D7
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end D7
end Formalism.MainNotions.LatticeGluingRadicals
end
noncomputable section
namespace Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Vec
variable {D : D7} {Λ : Formalism.MainNotions.S.UnitaryVolumeMass.Lt D} {T T' : ℕ}
end Vec
section ThmB
variable {D : D7} {Λ : Formalism.MainNotions.S.UnitaryVolumeMass.Lt D} {T T' : ℕ}
def d_IsGamma (Λ : Formalism.MainNotions.S.UnitaryVolumeMass.Lt D) (F : Formalism.MainNotions.S.UnitaryVolumeMass.Fl D T) (F' F'' : Formalism.MainNotions.S.UnitaryVolumeMass.Fl D T')
    (β : (hS D).V ≃ₗ[D.host.E] (hS D).V) (a b c d : D.host.E) : Prop :=
  ∀ y1 ∈ Ylift Λ F F', ∀ y2 ∈ Ylift Λ F F'', ∀ y1' ∈ Ylift' Λ F F', ∀ y2'' ∈ Ylift' Λ F F'',
    y1 - y2 ∈ Xsp F → y2'' - β y1' ∈ Xsp F'' →
      ∀ al al' : D.host.E, SgRel F F' y1 y1' al al' →
        SgRel F F'' y2 y2'' (a * al + b * al') (c * al + d * al')
def d_NormalsAgree (Λ : Formalism.MainNotions.S.UnitaryVolumeMass.Lt D) (F : Formalism.MainNotions.S.UnitaryVolumeMass.Fl D T) (F' F'' : Formalism.MainNotions.S.UnitaryVolumeMass.Fl D T')
    (β : (hS D).V ≃ₗ[D.host.E] (hS D).V) : Prop :=
  (∀ y ∈ Ylift Λ F F', y ∈ Ylift Λ F F'') ∧ (∀ y' ∈ Ylift' Λ F F', β y' ∈ Ylift' Λ F F'')
end ThmB
section Gen2
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {Λ : Submodule (𝓞 E) S.V} {T T' : E} {F : LFlag S r T} {F' F'' : LFlag S r T'}
  {β : S.V ≃ₗ[E] S.V} {g : ℕ}
end Gen2
section Final
variable {D : D7} {Λ : Formalism.MainNotions.S.UnitaryVolumeMass.Lt D} {T T' : ℕ}
def TheoremBFirstTwoSteps (D : D7) : Prop :=
  ∀ (u : D.what₂.Word) (T' : ℕ) (Λ : Formalism.MainNotions.S.UnitaryVolumeMass.Lt D) (F : Formalism.MainNotions.S.UnitaryVolumeMass.Fl D (Tu D u)) (F' F'' : Formalism.MainNotions.S.UnitaryVolumeMass.Fl D T')
    (β : (hS D).V ≃ₗ[D.host.E] (hS D).V),
    FixedHyp D Λ F → PrimeHyp D u T' → IsTerm Λ (gS D) F F' → IsTerm Λ (gS D) F F'' →
    IsPair Λ F F' F'' β (gS D) → s0 Λ F F' F'' β D.R.k = 1 →
    IsGeneric Λ (gS D) F F' → IsGeneric Λ (gS D) F F'' →
    ∀ a b c d : D.host.E, d_IsGamma Λ F F' F'' β a b c d →
      (∀ p ∈ (Formalism.HermitianLatticeCounting.LocalIntegralStructure.ZZ (gS D) : Set (D.host.E × D.host.E)),
        (a * p.1 + b * p.2, c * p.1 + d * p.2) ∈
          (Formalism.HermitianLatticeCounting.LocalIntegralStructure.ZZ (gS D) : Set (D.host.E × D.host.E))) ∧
      (∀ P : Ideal (𝓞 D.host.E), P.IsPrime →
        (((Tu D u : ℕ) : 𝓞 D.host.E) ∈ P ∨ (T' : 𝓞 D.host.E) ∈ P) →
        Formalism.HermitianLatticeCounting.LocalIntegralStructure.LocIn P (a - 1) (Tu D u) ∧ Formalism.HermitianLatticeCounting.LocalIntegralStructure.LocIn P c (Tu D u) ∧
          Formalism.HermitianLatticeCounting.LocalIntegralStructure.LocIn P b T' ∧ Formalism.HermitianLatticeCounting.LocalIntegralStructure.LocIn P (d - 1) T')
end Final
section Loc
variable {E : Type} [Field E] [NumberField E] [StarRing E]
def d_sO (E : Type) [Field E] [NumberField E] [StarRing E] : 𝓞 E →+* 𝓞 E :=
  RingOfIntegers.mapRingHom (starRingEnd E)
theorem d_sO_coe (c : 𝓞 E) : ((d_sO E c : 𝓞 E) : E) = star (c : E) := rfl
theorem d_sO_sO (c : 𝓞 E) : d_sO E (d_sO E c) = c := by
  apply RingOfIntegers.ext
  rw [d_sO_coe, d_sO_coe, star_star]
def d_bar (P : HeightOneSpectrum (𝓞 E)) : HeightOneSpectrum (𝓞 E) where
  asIdeal := Ideal.comap (d_sO E) P.asIdeal
  isPrime := Ideal.comap_isPrime _ _
  ne_bot := by
    intro h
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot P.ne_bot
    have h1 : d_sO E x ∈ Ideal.comap (d_sO E) P.asIdeal := by
      rw [Ideal.mem_comap, d_sO_sO]; exact hx
    rw [h, Ideal.mem_bot] at h1
    apply hx0
    rw [← d_sO_sO x, h1, map_zero]
end Loc
section Comp
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
def d_Comp {T T' : E} (F : LFlag S r T) (F' : LFlag S r T') (v : S.V) (a a' : E) : Prop :=
  ∃ x ∈ Xsp F, ∃ x' ∈ Xsp F', v = (a • F.fl.z + x) + (a' • F'.fl.z + x')
variable {T T' : E} {F : LFlag S r T} {F' : LFlag S r T'}
end Comp
section Comp2
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {T T' : E} {F : LFlag S r T} {F' : LFlag S r T'} {Λ : Submodule (𝓞 E) S.V}
end Comp2
section NN
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
abbrev d_lp (P : HeightOneSpectrum (𝓞 E)) (L : Submodule (𝓞 E) S.V) : Submodule (𝓞 E) S.V :=
  haveI := P.isPrime; Formalism.HermitianLatticesTheory.localization₂ P.asIdeal L
def d_PInt (P : HeightOneSpectrum (𝓞 E)) (x : E) : Prop :=
  ∃ s : 𝓞 E, s ∉ P.asIdeal ∧ ∃ c : 𝓞 E, (s : E) * x = c
variable {T T' : E} {F : LFlag S r T} {F' : LFlag S r T'} {Λ : Submodule (𝓞 E) S.V}
def d_NN (Λ : Submodule (𝓞 E) S.V) (g : ℕ) (F : LFlag S r T) (F' : LFlag S r T')
    (P : HeightOneSpectrum (𝓞 E)) (ta ta' : E) (y y' : S.V) : Prop :=
  ∃ θ ∈ Hp Λ F F', ∃ l ∈ d_lp P Λ, ∃ l' ∈ d_lp P Λ,
    θ + y + ta • F.fl.z - l ∈ Xsp F ∧ θ + y' + ta' • F'.fl.z - l' ∈ Xsp F' ∧
      l - l' ∈ d_lp P (NgX Λ g F F')
end NN
section Transfer
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {T T' : E} {F : LFlag S r T} {F' F'' : LFlag S r T'} {Λ : Submodule (𝓞 E) S.V}
  {β : S.V ≃ₗ[E] S.V} {g : ℕ}
end Transfer
section Glue
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
def d_Glue (Λ : Submodule (𝓞 E) S.V) : Prop :=
  ∀ U : Submodule E S.V, U ⊓ orth S U = ⊥ →
    {m | m ∈ U ∧ ∃ l ∈ Λ, l - m ∈ orth S U} = (dualIn S (Λ ⊓ toO S U) : Set S.V)
variable {T T' : E} {F : LFlag S r T} {F' : LFlag S r T'} {Λ : Submodule (𝓞 E) S.V}
end Glue
section Step1
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {T T' : E} {F : LFlag S r T} {F' : LFlag S r T'} {Λ : Submodule (𝓞 E) S.V}
end Step1
section Step1b
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {T T' : E}
structure d_TermHyp (Λ : Submodule (𝓞 E) S.V) (g : ℕ) (F : LFlag S r T) (F' : LFlag S r T') :
    Prop where
  lat : Submodule.IsLattice E Λ
  unim : Formalism.HermitianLatticesTheory.IsUnimodular S.hT Λ
  glue : d_Glue Λ
  g0 : g ≠ 0
  zt : F.zt = F.fl.z
  zΛ : F.fl.z ∈ Λ
  fix : IsFixedConv Λ g F
  zt' : F'.zt = F'.fl.z
  zΛ' : F'.fl.z ∈ Λ
  G : Gval F F' ≠ 0
  gen : IsGeneric Λ g F F'
variable {F : LFlag S r T} {F' : LFlag S r T'} {Λ : Submodule (𝓞 E) S.V} {g : ℕ}
theorem d_TermHyp.hU (H : d_TermHyp Λ g F F') : HU Λ F F' := a_HU Λ H.lat F F' H.zt H.zt'
variable {F'' : LFlag S r T'} {β : S.V ≃ₗ[E] S.V}
end Step1b
section Step2
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {Tn Tn' : ℕ} {F : LFlag S r (Tn : E)} {F' F'' : LFlag S r (Tn' : E)}
  {Λ : Submodule (𝓞 E) S.V} {g : ℕ} {β : S.V ≃ₗ[E] S.V}
end Step2
section FinalB
end FinalB
end Formalism.MainNotions.LatticeGluingRadicals
end
noncomputable section
namespace Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module IsDedekindDomain
section Den
variable {E : Type} [Field E] [NumberField E]
end Den
section Main
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {Λ : Submodule (𝓞 E) S.V} {T T' : E} {F : LFlag S r T} {F' : LFlag S r T'} {g : ℕ}
def frameDifference (F : LFlag S r T) (F' : LFlag S r T') (ξ : Matrix (Fin (r + 1)) (Fin (r + 1)) (𝓞 E))
    (b : Fin (r + 1)) : S.V := frame F' b - frameAct (frame F) ξ b
end Main
section D7
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end D7
end Formalism.MainNotions.LatticeGluingRadicals
end
noncomputable section
namespace Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module
section I
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
theorem i_star_int (o : 𝓞 E) : star (algebraMap (𝓞 E) E o) ∈ Set.range (algebraMap (𝓞 E) E) := by
  have h : IsIntegral ℤ (starRingEnd E (algebraMap (𝓞 E) E o)) :=
    map_isIntegral_int (starRingEnd E) o.isIntegral_coe
  exact ⟨⟨_, h⟩, rfl⟩
theorem i_mem_dual (L : Submodule (𝓞 E) S.V) (x : S.V) :
    x ∈ Formalism.HermitianLatticesTheory.dual S.hT L ↔ ∀ y ∈ L, S.hT y x ∈ (1 : Submodule (𝓞 E) E) :=
  Formalism.HermitianLatticesTheory.dualBasic_mem_dual S.hT L x
theorem i_cancel {U U' : Submodule E S.V} (hd : U ⊓ U' = ⊥) {A A' B B' : Submodule (𝓞 E) S.V}
    (hA : A ≤ toO S U) (hA' : A' ≤ toO S U) (hB' : B' ≤ toO S U')
    (h : A ⊔ B = A' ⊔ B') : A ≤ A' := by
  intro a ha
  have h1 : a ∈ A' ⊔ B' := h ▸ Submodule.mem_sup_left ha
  obtain ⟨a', ha', b', hb', e⟩ := Submodule.mem_sup.1 h1
  have h2 : b' ∈ U ⊓ U' := by
    refine ⟨?_, hB' hb'⟩
    have : b' = a - a' := by rw [← e]; abel
    rw [this]
    exact sub_mem (hA ha) (hA' ha')
  rw [hd, Submodule.mem_bot] at h2
  rw [← e, h2, add_zero]
  exact ha'
section Pair
variable (Λ : Submodule (𝓞 E) S.V) (hΛ : Submodule.IsLattice E Λ)
  (hu : Formalism.HermitianLatticesTheory.IsUnimodular S.hT Λ) {U U' : Submodule E S.V} (hc : IsCompl U U')
  (ho : ∀ x ∈ U, ∀ y ∈ U', S.hT x y = 0)
include ho in
theorem i_ho' : ∀ x ∈ U', ∀ y ∈ U, S.hT x y = 0 := by
  intro x hx y hy
  rw [a_herm, ho y hy x hx, star_zero]
include hu in
theorem i_int {x y : S.V} (hx : x ∈ Λ) (hy : y ∈ Λ) : S.hT x y ∈ (1 : Submodule (𝓞 E) E) := by
  have : y ∈ Formalism.HermitianLatticesTheory.dual S.hT Λ := by rw [hu]; exact hy
  exact (i_mem_dual Λ y).1 this x hx
def i_P (Λ : Submodule (𝓞 E) S.V) (U U' : Submodule E S.V) : Submodule (𝓞 E) S.V :=
  (Λ ⊔ toO S U') ⊓ toO S U
theorem i_mem_P {m : S.V} : m ∈ i_P Λ U U' ↔ m ∈ U ∧ ∃ l ∈ Λ, l - m ∈ U' := by
  unfold i_P
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨l, hl, w, hw, e⟩ := Submodule.mem_sup.1 h1
    refine ⟨h2, l, hl, ?_⟩
    have : l - m = -w := by rw [← e]; abel
    rw [this]; exact neg_mem hw
  · rintro ⟨h2, l, hl, hw⟩
    refine ⟨?_, h2⟩
    have : m = l + -(l - m) := by abel
    rw [this]
    exact Submodule.add_mem_sup hl (neg_mem (S := Submodule (𝓞 E) S.V) (s := toO S U') hw)
include hc in
theorem i_exists_P {l : S.V} (hl : l ∈ Λ) : ∃ p ∈ i_P Λ U U', l - p ∈ U' := by
  have h1 : l ∈ U ⊔ U' := by rw [hc.sup_eq_top]; trivial
  obtain ⟨p, hp, w, hw, e⟩ := Submodule.mem_sup.1 h1
  have h2 : l - p = w := by rw [← e]; abel
  exact ⟨p, (i_mem_P Λ).2 ⟨hp, l, hl, h2 ▸ hw⟩, h2 ▸ hw⟩
include hu hc ho in
theorem i_dualP : Formalism.HermitianLatticesTheory.dual S.hT (i_P Λ U U') ⊓ toO S U = Λ ⊓ toO S U := by
  have ho' := i_ho' ho
  ext u
  rw [Submodule.mem_inf, Submodule.mem_inf]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    have hu' : Formalism.HermitianLatticesTheory.dual S.hT Λ = Λ := hu
    rw [← hu', i_mem_dual]
    intro l hl
    obtain ⟨p, hp, hw⟩ := i_exists_P Λ hc hl
    have : S.hT l u = S.hT p u := by
      have e : l = p + (l - p) := by abel
      rw [e, map_add, LinearMap.add_apply, ho' _ hw u h2, add_zero]
    rw [this]
    exact (i_mem_dual _ u).1 h1 p hp
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    rw [i_mem_dual]
    intro p hp
    obtain ⟨hpU, l, hl, hw⟩ := (i_mem_P Λ).1 hp
    have : S.hT p u = S.hT l u := by
      have e : l = p + (l - p) := by abel
      rw [e, map_add, LinearMap.add_apply, ho' _ hw u h2, add_zero]
    rw [this]
    exact i_int Λ hu hl h1
theorem i_fg_of_le {L A : Submodule (𝓞 E) S.V} (hL : L.FG) (h : A ≤ L) : A.FG := by
  have h1 : Module.Finite (𝓞 E) L := Module.Finite.iff_fg.2 hL
  have h2 : IsNoetherian (𝓞 E) L := isNoetherian_of_isNoetherianRing_of_finite (𝓞 E) L
  exact (isNoetherian_submodule.1 h2) _ h
include hΛ hc in
theorem sum_of_intersections_is_lattice : Submodule.IsLattice E ((Λ ⊓ toO S U) ⊔ (Λ ⊓ toO S U')) := by
  refine ⟨i_fg_of_le hΛ.fg (sup_le inf_le_left inf_le_left), ?_⟩
  rw [a_span_sup, a_span_inf Λ hΛ U, a_span_inf Λ hΛ U', hc.sup_eq_top]
theorem i_M_le_P : Λ ⊓ toO S U ≤ i_P Λ U U' :=
  fun m hm => (i_mem_P Λ).2 ⟨hm.2, m, hm.1, by simp⟩
include hu ho in
theorem i_PN_le : i_P Λ U U' ⊔ (Λ ⊓ toO S U') ≤
    Formalism.HermitianLatticesTheory.dual S.hT ((Λ ⊓ toO S U) ⊔ (Λ ⊓ toO S U')) := by
  have ho' := i_ho' ho
  intro x hx
  rw [i_mem_dual]
  intro y hy
  obtain ⟨p, hp, n, hn, rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨m, hm, n', hn', rfl⟩ := Submodule.mem_sup.1 hy
  obtain ⟨hpU, l, hl, hw⟩ := (i_mem_P Λ).1 hp
  have e1 : S.hT m n = 0 := ho m hm.2 n hn.2
  have e2 : S.hT n' p = 0 := ho' n' hn'.2 p hpU
  have e3 : S.hT m p = S.hT m l := by
    have e : l = p + (l - p) := by abel
    rw [e, map_add, ho m hm.2 _ hw, add_zero]
  simp only [map_add, LinearMap.add_apply, e1, e2, e3, add_zero, zero_add]
  exact add_mem (i_int Λ hu hm.1 hl) (i_int Λ hu hn'.1 hn.1)
include hΛ hu hc ho in
theorem i_PN_lat : Submodule.IsLattice E (i_P Λ U U' ⊔ (Λ ⊓ toO S U')) := by
  have h0 := sum_of_intersections_is_lattice Λ hΛ hc
  have hD := (Formalism.HermitianLatticesTheory.dualLattice (𝓞 E) E S.V S.hT S.herm S.nondeg i_star_int _ h0).1
  refine ⟨i_fg_of_le hD.fg (i_PN_le Λ hu ho), ?_⟩
  rw [eq_top_iff, ← h0.span_eq_top]
  exact Submodule.span_mono (sup_le_sup_right (i_M_le_P Λ) _)
include hΛ hu hc ho in

theorem i_proj_eq : i_P Λ U U' = dualIn S (Λ ⊓ toO S U) := by
  have ho' := i_ho' ho
  have hd : U ⊓ U' = ⊥ := hc.inf_eq_bot
  have DOS := Formalism.HermitianLatticesTheory.dualOrthSum (𝓞 E) E S.V S.hT U U' hc ho ho'
  have e1 := DOS (i_P Λ U U') (Λ ⊓ toO S U') (fun x hx => hx.2) (fun x hx => hx.2)
  rw [i_dualP Λ hu hc ho] at e1
  have e2 := DOS (Λ ⊓ toO S U) (Formalism.HermitianLatticesTheory.dual S.hT (Λ ⊓ toO S U') ⊓ toO S U') (fun x hx => hx.2)
    (fun x hx => hx.2)
  have e3 := (Formalism.HermitianLatticesTheory.dualLattice (𝓞 E) E S.V S.hT S.herm S.nondeg i_star_int _
    (i_PN_lat Λ hΛ hu hc ho)).2.1
  rw [e1, e2] at e3
  have e4 : dualIn S (Λ ⊓ toO S U) = Formalism.HermitianLatticesTheory.dual S.hT (Λ ⊓ toO S U) ⊓ toO S U := by
    show Formalism.HermitianLatticesTheory.dual S.hT (Λ ⊓ toO S U) ⊓
      (Submodule.span E ((Λ ⊓ toO S U : Submodule (𝓞 E) S.V) : Set S.V)).restrictScalars (𝓞 E) = _
    rw [a_span_inf Λ hΛ U]
  rw [e4]
  exact le_antisymm (i_cancel hd inf_le_right inf_le_right inf_le_right e3.symm)
    (i_cancel hd inf_le_right inf_le_right inf_le_right e3)
include hc in
theorem i_sub_proj (x : S.V) : x - U.projection U' hc x ∈ U' := by
  rw [← Submodule.projection_apply_eq_zero_iff hc, map_sub,
    Submodule.projection_apply_of_mem_left hc (Submodule.projection_apply_mem hc x), sub_self]
def projectionToDualIntersection : Λ →ₗ[𝓞 E] dualIn S (Λ ⊓ toO S U) :=
  LinearMap.codRestrict _ (((U.projection U' hc).restrictScalars (𝓞 E)) ∘ₗ Λ.subtype)
    (fun l => by
      rw [← i_proj_eq Λ hΛ hu hc ho]
      exact (i_mem_P Λ).2 ⟨Submodule.projection_apply_mem hc _, l, l.2, i_sub_proj hc _⟩)
end Pair
section Loc
variable (p : Ideal (𝓞 E)) [p.IsPrime] (A B : Submodule (𝓞 E) S.V)
theorem i_mem_locP {L : Submodule (𝓞 E) S.V} {x : S.V} :
    x ∈ Formalism.HermitianLatticesTheory.localization₂ p L ↔ ∃ s ∈ p.primeCompl, s • x ∈ L := Iff.rfl
theorem i_le_locP (L : Submodule (𝓞 E) S.V) : L ≤ Formalism.HermitianLatticesTheory.localization₂ p L :=
  Formalism.HermitianLatticesTheory.locBasic_le_locS _ L
def i_g : (A ⧸ B.comap A.subtype) →ₗ[𝓞 E]
    (Formalism.HermitianLatticesTheory.localization₂ p A ⧸ (Formalism.HermitianLatticesTheory.localization₂ p B).comap (Formalism.HermitianLatticesTheory.localization₂ p A).subtype) :=
  Submodule.mapQ _ _ (Submodule.inclusion (i_le_locP p A)) (fun _ hx => i_le_locP p B hx)
theorem i_g_mk (a : A) : i_g p A B (Submodule.Quotient.mk a) =
    Submodule.Quotient.mk ⟨(a : S.V), i_le_locP p A a.2⟩ := rfl
instance i_isLoc : IsLocalizedModule p.primeCompl (i_g p A B) where
  map_units s := by
    rw [Module.End.isUnit_iff]
    have hs0 : (algebraMap (𝓞 E) E (s : 𝓞 E)) ≠ 0 := by
      have : (s : 𝓞 E) ≠ 0 := fun h => s.2 (h ▸ p.zero_mem)
      simpa using this
    constructor
    · rw [injective_iff_map_eq_zero]
      intro q hq
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
      rw [Module.algebraMap_end_apply, Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul,
        Submodule.Quotient.mk_eq_zero] at hq
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      obtain ⟨t, ht, h⟩ := (i_mem_locP p).1 (show (s : 𝓞 E) • (x : S.V) ∈ Formalism.HermitianLatticesTheory.localization₂ p B from hq)
      exact (i_mem_locP p).2 ⟨t * s, p.primeCompl.mul_mem ht s.2, by rw [mul_smul]; exact h⟩
    · intro q
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
      obtain ⟨t, ht, h⟩ := (i_mem_locP p).1 x.2
      have e : (s : 𝓞 E) • ((algebraMap (𝓞 E) E (s : 𝓞 E))⁻¹ • (x : S.V)) = x := by
        rw [← IsScalarTower.algebraMap_smul E (s : 𝓞 E), smul_smul, mul_inv_cancel₀ hs0, one_smul]
      have hy : (algebraMap (𝓞 E) E (s : 𝓞 E))⁻¹ • (x : S.V) ∈ Formalism.HermitianLatticesTheory.localization₂ p A :=
        (i_mem_locP p).2 ⟨t * s, p.primeCompl.mul_mem ht s.2, by rw [mul_smul, e]; exact h⟩
      refine ⟨Submodule.Quotient.mk ⟨_, hy⟩, ?_⟩
      rw [Module.algebraMap_end_apply, ← Submodule.Quotient.mk_smul, Submodule.mkQ_apply]
      congr 1
      exact Subtype.ext e
  surj y := by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨t, ht, h⟩ := (i_mem_locP p).1 x.2
    exact ⟨(Submodule.Quotient.mk ⟨t • (x : S.V), h⟩, ⟨t, ht⟩), rfl⟩
  exists_of_eq := by
    intro x₁ x₂ h
    obtain ⟨a₁, rfl⟩ := Submodule.mkQ_surjective _ x₁
    obtain ⟨a₂, rfl⟩ := Submodule.mkQ_surjective _ x₂
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, i_g_mk, i_g_mk, Submodule.Quotient.eq] at h
    obtain ⟨t, ht, h'⟩ := (i_mem_locP p).1 (show (a₁ : S.V) - a₂ ∈ Formalism.HermitianLatticesTheory.localization₂ p B from h)
    refine ⟨⟨t, ht⟩, ?_⟩
    rw [Submonoid.mk_smul, Submonoid.mk_smul, Submodule.mkQ_apply, Submodule.mkQ_apply,
      ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
    show t • (a₁ : S.V) - t • (a₂ : S.V) ∈ B
    rw [← smul_sub]; exact h'
variable {A B}
end Loc
end I
section D7
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end D7
end Formalism.MainNotions.LatticeGluingRadicals
end
noncomputable section
namespace Formalism.MainNotions.LatticeGluingRadicals
open NumberField Module IsDedekindDomain Formalism.HermitianLatticesTheory
section Loc
variable {E : Type} [Field E] [NumberField E] {W : Type} [AddCommGroup W] [Module (𝓞 E) W]
def g_Comm (A B : Submodule (𝓞 E) W) : Prop := ∃ d : 𝓞 E, d ≠ 0 ∧ ∀ x ∈ A, d • x ∈ B
def g_idx (A B : Submodule (𝓞 E) W) : ℕ := Nat.card (A ⧸ B.comap A.subtype)
def g_Psi (A B : Submodule (𝓞 E) W) : ℝ :=
  ∏ᶠ P : HeightOneSpectrum (𝓞 E), ((Ideal.absNorm P.asIdeal : ℕ) : ℝ) ^ (locLen P.asIdeal A B)
end Loc
end Formalism.MainNotions.LatticeGluingRadicals
end
noncomputable section
namespace Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module IsDedekindDomain Formalism.HermitianLatticesTheory
section Idx
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
def g_StarInt (E : Type) [Field E] [NumberField E] [StarRing E] : Prop :=
  ∀ o : 𝓞 E, ∃ o' : 𝓞 E, (o' : E) = star (o : E)
end Idx
end Formalism.MainNotions.LatticeGluingRadicals
end
noncomputable section
namespace Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module Formalism.HermitianLatticesTheory
section Tr
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
def g_hU (S : HSpace E) (U : Submodule E S.V) : U →ₗ⋆[E] U →ₗ[E] E := S.hT.domRestrict₁₂ U U
def g_iota (U : Submodule E S.V) : U →ₗ[𝓞 E] S.V := U.subtype.restrictScalars (𝓞 E)
end Tr
end Formalism.MainNotions.LatticeGluingRadicals
end
noncomputable section
namespace Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module
section Gen
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
def g_DetIndexG (S : HSpace E) : Prop :=
  ∀ M₁ M₂ : Submodule (𝓞 E) S.V, M₂ ≤ M₁ → M₁.FG → spanE S M₁ = spanE S M₂ →
    spanE S M₁ ⊓ orth S (spanE S M₁) = ⊥ →
    latDet S M₂ = latDet S M₁ * (Nat.card (M₁ ⧸ M₂.comap M₁.subtype) : ℝ)
variable (Λ : Submodule (𝓞 E) S.V) {T T' : E} (F : LFlag S r T) (F' : LFlag S r T') (g : ℕ)
end Gen
section D7
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def g_DetIndex (D : D7) : Prop := g_DetIndexG (hS D)
def g_GlueDet (D : D7) : Prop :=
  ∀ Λ : Submodule (𝓞 D.host.E) (hS D).V, Submodule.IsLattice D.host.E Λ →
    Formalism.HermitianLatticesTheory.IsUnimodular (hS D).hT Λ → ∀ U : Submodule D.host.E (hS D).V, U ⊓ orth (hS D) U = ⊥ →
      latDet (hS D) (Λ ⊓ toO (hS D) U) = latDet (hS D) (Λ ⊓ toO (hS D) (orth (hS D) U))
end D7
end Formalism.MainNotions.LatticeGluingRadicals
end
noncomputable section
namespace Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module Formalism.HermitianLatticesTheory
section Fin
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
end Fin
section D7
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end D7
end Formalism.MainNotions.LatticeGluingRadicals
end
noncomputable section
namespace Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module Formalism.HermitianLatticesTheory
section H1
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
end H1
end Formalism.MainNotions.LatticeGluingRadicals
end
noncomputable section
namespace Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module Formalism.HermitianLatticesTheory
section H2
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
end H2
end Formalism.MainNotions.LatticeGluingRadicals
end
noncomputable section
namespace Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module Formalism.HermitianLatticesTheory
section H3
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
def h_Pr (L : Submodule (𝓞 E) S.V) (Hs Θ : Submodule E S.V) : Submodule (𝓞 E) S.V :=
  (L ⊔ toO S Θ) ⊓ toO S (Hs ⊓ orth S Θ)
end H3
end Formalism.MainNotions.LatticeGluingRadicals
end
noncomputable section
namespace Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module Formalism.HermitianLatticesTheory
section H4
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {Λ : Submodule (𝓞 E) S.V} {T T' : E} {g : ℕ}
variable {F : LFlag S r T} {F' F'' : LFlag S r T'} {β : S.V ≃ₗ[E] S.V}
end H4
section D7
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end D7
end Formalism.MainNotions.LatticeGluingRadicals
end
noncomputable section
namespace Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module Formalism.HermitianLatticesTheory
section H5
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
end H5
section D7
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end D7
end Formalism.MainNotions.LatticeGluingRadicals
end
noncomputable section
namespace Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def Lem1Det (D : D7) : Prop :=
  ∀ (u : D.what₂.Word) (T' : ℕ) (Λ : VanishingOnXAndXPlusGluing.LatS D) (F : VanishingOnXAndXPlusGluing.FlS D (Tu D u)) (F' : VanishingOnXAndXPlusGluing.FlS D T'),
    FixedHyp D Λ F → PrimeHyp D u T' → IsTerm Λ (gS D) F F' →
      latDet (hS D) (La Λ (gS D) F F') =
        NG Λ F F' / ((Nat.card (BQ Λ F F') : ℝ) * (iIdx Λ (gS D) F F' : ℝ))
def RadicalDeterminantIdentity (D : D7) : Prop :=
  ∀ (u : D.what₂.Word) (T' : ℕ) (Λ : VanishingOnXAndXPlusGluing.LatS D) (F : VanishingOnXAndXPlusGluing.FlS D (Tu D u)) (F' F'' : VanishingOnXAndXPlusGluing.FlS D T')
    (β : (hS D).V ≃ₗ[D.host.E] (hS D).V),
    FixedHyp D Λ F → PrimeHyp D u T' → IsTerm Λ (gS D) F F' → IsTerm Λ (gS D) F F'' →
    IsPair Λ F F' F'' β (gS D) → 2 ≤ s0 Λ F F' F'' β D.R.k →
      ∀ W : Submodule D.host.E (hS D).V, WHyp D F W →
        latDet (hS D) (Mlat Λ F F' F'' β (gS D)) ^ 2 =
          latDet (hS D) (La Λ (gS D) F F') * latDet (hS D) (La Λ (gS D) F F'') /
            (latDet (hS D) (Psi Λ F F' F'' β W (La Λ (gS D) F F')) *
              latDet (hS D) (Psi Λ F F' F'' β W (La Λ (gS D) F F'')))
def ExistsW (D : D7) : Prop :=
  ∀ (T : ℕ) (F : VanishingOnXAndXPlusGluing.FlS D T), 0 < T → ∃ W : Submodule D.host.E (hS D).V, WHyp D F W
def ThmAIneq (D : D7) : Prop :=
  ∀ (u : D.what₂.Word) (T' : ℕ) (Λ : VanishingOnXAndXPlusGluing.LatS D) (F : VanishingOnXAndXPlusGluing.FlS D (Tu D u)) (F' F'' : VanishingOnXAndXPlusGluing.FlS D T')
    (β : (hS D).V ≃ₗ[D.host.E] (hS D).V),
    FixedHyp D Λ F → PrimeHyp D u T' → IsTerm Λ (gS D) F F' → IsTerm Λ (gS D) F F'' →
    IsPair Λ F F' F'' β (gS D) → 2 ≤ s0 Λ F F' F'' β D.R.k →
    (BNondeg Λ F F' F'' β →
      latDet (hS D) (Mlat Λ F F' F'' β (gS D)) * (iIdx Λ (gS D) F F' : ℝ) * (iIdx Λ (gS D) F F'' : ℝ) ≤
        (2 / ((gS D : ℕ) : ℝ)) ^ ((s0 Λ F F' F'' β D.R.k - 1) * D.R.f) *
          Real.sqrt (G0 Λ (gS D) F F' * G0 Λ (gS D) F F'')) ∧
    (¬ BNondeg Λ F F' F'' β →
      latDet (hS D) (Mlat Λ F F' F'' β (gS D)) * (iIdx Λ (gS D) F F' : ℝ) * (iIdx Λ (gS D) F F'' : ℝ) ≤
        (2 / ((gS D : ℕ) : ℝ)) ^ ((s0 Λ F F' F'' β D.R.k - 2) * D.R.f) *
          Real.sqrt (G0 Λ (gS D) F F' * G0 Λ (gS D) F F'') * (((Tu D u : ℕ) : ℝ) ^ D.R.f)⁻¹ *
          placeProd (fun τ : D.host.E →+* ℂ =>
            onePlusChSh (Tu D u) T' F F' τ * onePlusChSh (Tu D u) T' F F'' τ))
section Fam
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
end Fam
end Formalism.MainNotions.LatticeGluingRadicals
end
noncomputable section
namespace Formalism.MainNotions.LatticeGluingRadicals
open NumberField Module
section Del
variable {E : Type} [Field E] [NumberField E]
variable {e : ℕ}
def j_Lat (A : Submodule (𝓞 E) (Fin e → E)) : Prop :=
  A.FG ∧ Submodule.span E (A : Set (Fin e → E)) = ⊤
def j_IsBasisOf (A : Submodule (𝓞 E) (Fin e → E))
    (a : Basis (Fin (finrank ℚ (Fin e → E))) ℚ (Fin e → E)) : Prop :=
  A.toAddSubgroup = AddSubgroup.closure (Set.range a)
def j_del (A : Submodule (𝓞 E) (Fin e → E)) : ℚ := by
  classical
  exact if h : ∃ a, j_IsBasisOf A a then |(Module.finBasis ℚ (Fin e → E)).det (fun i => Classical.choose h i)| else 0
end Del
end Formalism.MainNotions.LatticeGluingRadicals
end
noncomputable section
namespace Formalism.MainNotions.LatticeGluingRadicals
open NumberField Module
section Chain
variable {E : Type} [Field E] [NumberField E] {e : ℕ}
def j_smulEquiv (e : ℕ) (c : E) (hc : c ≠ 0) : (Fin e → E) ≃ₗ[E] (Fin e → E) :=
  LinearEquiv.smulOfNeZero E (Fin e → E) c hc
end Chain
end Formalism.MainNotions.LatticeGluingRadicals
end
noncomputable section
namespace Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module Formalism.HermitianLatticesTheory
section Tr
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {e : ℕ}
def j_iota (u : Fin e → S.V) : (Fin e → E) →ₗ[E] S.V := Fintype.linearCombination E u
def j_iotaO (u : Fin e → S.V) : (Fin e → E) →ₗ[𝓞 E] S.V := (j_iota u).restrictScalars (𝓞 E)
end Tr
end Formalism.MainNotions.LatticeGluingRadicals
end
noncomputable section
namespace Formalism.MainNotions.LatticeGluingRadicals
open Module
section Arch
variable {E : Type} [Field E] [StarRing E]
end Arch
end Formalism.MainNotions.LatticeGluingRadicals
end
noncomputable section
namespace Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module Formalism.HermitianLatticesTheory
section Norm
variable {E : Type} [Field E] [NumberField E]
def j_matEquiv {e : ℕ} (M : Matrix (Fin e) (Fin e) E) (h : M.det ≠ 0) : (Fin e → E) ≃ₗ[E] (Fin e → E) :=
  LinearMap.equivOfDetNeZero (Matrix.toLin' M) (by rwa [LinearMap.det_toLin'])
end Norm
section Main
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {e : ℕ}
end Main
end Formalism.MainNotions.LatticeGluingRadicals
end
noncomputable section
namespace Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module Formalism.HermitianLatticesTheory
section Main
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {e : ℕ}
end Main
end Formalism.MainNotions.LatticeGluingRadicals
end
noncomputable section
namespace Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module
section Orth
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
end Orth
end Formalism.MainNotions.LatticeGluingRadicals
end
noncomputable section
namespace Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module Formalism.HermitianLatticesTheory
section J8
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {e : ℕ}
end J8
end Formalism.MainNotions.LatticeGluingRadicals
end
noncomputable section
namespace Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module Formalism.HermitianLatticesTheory
section modelEmbedding
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {e : ℕ}
def j_bLin (S : HSpace E) (β : S.V ≃ₗ[E] S.V) : S.V →ₗ⋆[E] S.V →ₗ[E] E :=
  S.hT - S.hT.comp (β : S.V →ₗ[E] S.V)
end modelEmbedding
end Formalism.MainNotions.LatticeGluingRadicals
end
noncomputable section
namespace Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module Formalism.HermitianLatticesTheory
section J9
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {Λ : Submodule (𝓞 E) S.V} {T T' : E} {g : ℕ}
variable {F : LFlag S r T} {F' F'' : LFlag S r T'} {β : S.V ≃ₗ[E] S.V}
end J9
section D7
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end D7
end Formalism.MainNotions.LatticeGluingRadicals
end
noncomputable section
namespace Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def ThmADeg (D : D7) : Prop :=
  ∀ (u : D.what₂.Word) (T' : ℕ) (Λ : VanishingOnXAndXPlusGluing.LatS D) (F : VanishingOnXAndXPlusGluing.FlS D (Tu D u)) (F' F'' : VanishingOnXAndXPlusGluing.FlS D T')
    (β : (hS D).V ≃ₗ[D.host.E] (hS D).V),
    FixedHyp D Λ F → PrimeHyp D u T' → IsTerm Λ (gS D) F F' → IsTerm Λ (gS D) F F'' →
    IsPair Λ F F' F'' β (gS D) → 2 ≤ s0 Λ F F' F'' β D.R.k → ¬ BNondeg Λ F F' F'' β →
      latDet (hS D) (Mlat Λ F F' F'' β (gS D)) * (iIdx Λ (gS D) F F' : ℝ) * (iIdx Λ (gS D) F F'' : ℝ) ≤
        (2 / ((gS D : ℕ) : ℝ)) ^ ((s0 Λ F F' F'' β D.R.k - 2) * D.R.f) *
          Real.sqrt (G0 Λ (gS D) F F' * G0 Λ (gS D) F F'') * (((Tu D u : ℕ) : ℝ) ^ D.R.f)⁻¹ *
          placeProd (fun τ : D.host.E →+* ℂ =>
            onePlusChSh (Tu D u) T' F F' τ * onePlusChSh (Tu D u) T' F F'' τ)
end Formalism.MainNotions.LatticeGluingRadicals
end
noncomputable section
namespace Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module
section K1
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {T T' : E}
def k_IsZc (F : LFlag S r T) (F'' : LFlag S r T') (f : S.V →ₗ[E] E) : Prop :=
  f F.fl.z = 1 ∧ (∀ x ∈ Xsp F, f x = 0) ∧ (∀ x ∈ Xplus F'', f x = 0)
def k_al (f : S.V →ₗ[E] E) (β : S.V ≃ₗ[E] S.V) : S.V →ₗ[E] E :=
  f ∘ₗ (LinearMap.id - (β : S.V →ₗ[E] S.V))
variable {Λ : Submodule (𝓞 E) S.V} {g : ℕ}
variable {F : LFlag S r T} {F' F'' : LFlag S r T'} {β : S.V ≃ₗ[E] S.V}
end K1
end Formalism.MainNotions.LatticeGluingRadicals
end
noncomputable section
namespace Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module
section K2
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {T T' : ℕ}
variable {Λ : Submodule (𝓞 E) S.V} {g : ℕ}
variable {F : LFlag S r (T : E)} {F' F'' : LFlag S r (T' : E)} {β : S.V ≃ₗ[E] S.V}
end K2
end Formalism.MainNotions.LatticeGluingRadicals
end
noncomputable section
namespace Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module
section K3
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {T T' : E}
variable {Λ : Submodule (𝓞 E) S.V} {g : ℕ}
variable {F : LFlag S r T} {F' F'' : LFlag S r T'} {β : S.V ≃ₗ[E] S.V}
abbrev k_O (E : Type) [Field E] [NumberField E] : Submodule (𝓞 E) E := 1
theorem k_f_UU {f : S.V →ₗ[E] E} (hf : k_IsZc F F'' f) (hz : F.zt = F.fl.z) (hz'' : F''.zt = F''.fl.z) :
    UU Λ F F'' ≤ (k_O E).comap (f.restrictScalars (𝓞 E)) := by
  unfold UU
  refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_
  · intro x hx
    show f x ∈ k_O E
    rw [hf.2.1 x hx.2]; exact zero_mem _
  · rw [Submodule.span_singleton_le_iff_mem, hz]
    show f F.fl.z ∈ k_O E
    rw [hf.1]; exact Submodule.one_le.1 le_rfl
  · intro x hx
    show f x ∈ k_O E
    rw [hf.2.2 x (c_X_le_Xplus F'' hx.2)]; exact zero_mem _
  · rw [Submodule.span_singleton_le_iff_mem, hz'']
    show f F''.fl.z ∈ k_O E
    rw [hf.2.2 _ (c_z_mem_Xplus F'')]; exact zero_mem _
def k_fbar {f : S.V →ₗ[E] E} (hf : k_IsZc F F'' f) (hz : F.zt = F.fl.z) (hz'' : F''.zt = F''.fl.z) :
    BQ Λ F F'' →ₗ[𝓞 E] (E ⧸ k_O E) :=
  Submodule.liftQ _ ((k_O E).mkQ ∘ₗ (f.restrictScalars (𝓞 E)) ∘ₗ (BLat Λ F F'').subtype)
    (fun w hw => by
      rw [LinearMap.mem_ker]
      show (k_O E).mkQ (f (w : S.V)) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact k_f_UU hf hz hz'' hw)
def integralPartOfModule (f : S.V →ₗ[E] E) (β : S.V ≃ₗ[E] S.V) (L : Submodule (𝓞 E) S.V) : Submodule (𝓞 E) S.V :=
  L ⊓ (k_O E).comap ((k_al f β).restrictScalars (𝓞 E))
end K3
end Formalism.MainNotions.LatticeGluingRadicals
end
noncomputable section
namespace Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module
section InfinitePlaceStep
variable {E : Type} [Field E] [NumberField E]
variable {W : Type} [AddCommGroup W] [Module E W] [Module (𝓞 E) W] [IsScalarTower (𝓞 E) E W]
end InfinitePlaceStep
section FinitePlaceStep
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
end FinitePlaceStep
end Formalism.MainNotions.LatticeGluingRadicals
end
noncomputable section
namespace Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module
section K5
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
end K5
end Formalism.MainNotions.LatticeGluingRadicals
end
noncomputable section
namespace Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module
section Defs
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
variable (Λ : Submodule (𝓞 E) S.V) (g : ℕ) (F : LFlag S r T) (F' F'' : LFlag S r T') (β : S.V ≃ₗ[E] S.V)
def k_Psi : Submodule (𝓞 E) S.V := h_Pr (La Λ g F F') (Hp Λ F F') (Th Λ F F' F'' β)
def k_Sp : Submodule E S.V := Hp Λ F F' ⊓ orth S (Th Λ F F' F'' β)
def k_ln : Submodule E S.V := radL Λ F F' F'' β ⊓ orth S (Th Λ F F' F'' β)
def rankOnePart : Submodule (𝓞 E) S.V := k_Psi Λ g F F' F'' β ⊓ toO S (k_ln Λ F F' F'' β)
def k_Q : Submodule (𝓞 E) S.V := h_Pr (k_Psi Λ g F F' F'' β) (k_Sp Λ F F' F'' β) (k_ln Λ F F' F'' β)
end Defs
section K6
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {T T' : ℕ}
variable {Λ : Submodule (𝓞 E) S.V} {g : ℕ}
variable {F : LFlag S r (T : E)} {F' F'' : LFlag S r (T' : E)} {β : S.V ≃ₗ[E] S.V}
end K6
end Formalism.MainNotions.LatticeGluingRadicals
end
noncomputable section
namespace Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module
section K7
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {T T' : E}
variable {Λ : Submodule (𝓞 E) S.V} {g : ℕ}
variable {F : LFlag S r T} {F' F'' : LFlag S r T'} {β : S.V ≃ₗ[E] S.V}
end K7
end Formalism.MainNotions.LatticeGluingRadicals
end
noncomputable section
namespace Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module
section K8
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {T T' : ℕ}
variable {Λ : Submodule (𝓞 E) S.V} {g : ℕ}
variable {F : LFlag S r (T : E)} {F' F'' : LFlag S r (T' : E)} {β : S.V ≃ₗ[E] S.V}
end K8
end Formalism.MainNotions.LatticeGluingRadicals
end
noncomputable section
namespace Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end Formalism.MainNotions.LatticeGluingRadicals
end
noncomputable section
namespace Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Fam
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
end Fam
end Formalism.MainNotions.LatticeGluingRadicals
end


