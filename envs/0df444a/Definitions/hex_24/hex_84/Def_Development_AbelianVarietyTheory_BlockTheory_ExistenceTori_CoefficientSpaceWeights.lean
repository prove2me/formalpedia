-- Prove2me | Definitions.hex_24.hex_84.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_CoefficientSpaceWeights
-- name    : Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_CoefficientSpaceWeights
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T11:37:22.585163+00:00
-- url     : https://prove2.me/theorems/24844ba1-a173-5fca-8bee-cef195d8d4c4
-- title:
--   Coefficient Space Weights
-- statement:
--   Definitions and structural lemmas for Coefficient Space Weights, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ExistenceTori/CoefficientSpaceWeights.lean

import Mathlib
import Definitions.hex_3e.hex_34.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClass
import Definitions.hex_e6.hex_8e.Def_Formalism_LocalToGlobal_Divisibility_CoefMod
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_94.hex_08.Thm_Formalism_GradedWeylDivisibility_hwMem
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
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
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.CoefficientSpaceWeights
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor NumberField MvPolynomial Formalism.BasicNotions Formalism.L2.Pj Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
abbrev Psi (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) : Type := {τ : E →+* ℂ // InPsi H τ}
instance instFintypePsi (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) : Fintype (Psi H) := Fintype.ofFinite _
def IsPartFam (Dw : Datum H) (a : (E →+* ℂ) × ℕ → ℕ) : Prop :=
  ∀ (σ : E →+* ℂ) (i j : ℕ), i ≤ j → j < Dw.mult σ → a (σ, j) ≤ a (σ, i)
def part (Dw : Datum H) (a : (E →+* ℂ) × ℕ → ℕ) (σ : E →+* ℂ) (i : ℕ) : ℕ :=
  if i < Dw.mult σ then a (σ, i) else 0
theorem part_anti {Dw : Datum H} {a : (E →+* ℂ) × ℕ → ℕ} (ha : IsPartFam Dw a) (σ : E →+* ℂ) :
    Antitone (part Dw a σ) := by
  intro i j hij
  unfold part
  by_cases hj : j < Dw.mult σ
  · rw [if_pos hj, if_pos (lt_of_le_of_lt hij hj)]
    exact ha σ i j hij hj
  · rw [if_neg hj]
    exact Nat.zero_le _
def lamP (Dw : Datum H) (n : ℕ) {a : (E →+* ℂ) × ℕ → ℕ} (ha : IsPartFam Dw a) (d : Psi H → ℤ) (τ : Psi H) :
    DomWeight n where
  w i := (part Dw a τ.1 i.val : ℤ) - (part Dw a (ComplexEmbedding.conjugate τ.1) (Fin.rev i).val : ℤ) + d τ
  anti := by
    intro i j hij
    have h1 := part_anti ha τ.1 (show i.val ≤ j.val from hij)
    have h2 := part_anti ha (ComplexEmbedding.conjugate τ.1)
      (show (Fin.rev j).val ≤ (Fin.rev i).val from Fin.rev_le_rev.mpr hij)
    simp only
    omega
def dTw (Dw : Datum H) (e : Psi H → ℤ) (τ : Psi H) : ℤ := ((Dw.p : ℤ) - Dw.q - 1) / 2 - e τ
variable {l : Level H} (Dw : Datum H) (c : Coeff l) (n : ℕ)
def embPsi : Psi H → E →+* c.F := fun τ => embF c τ.1
variable {a : (E →+* ℂ) × ℕ → ℕ} (ha : IsPartFam Dw a) (d : Psi H → ℤ)
abbrev CoefSp : Type := VV c.F (lamP Dw n ha d)
def coefRep : GL (Fin n) E →* Module.End c.F (CoefSp Dw c n ha d) :=
  rhoVr (embPsi c) (lamP Dw n ha d)
open Classical in

def coefAct (γ : Matrix (Fin n) (Fin n) E) : CoefSp Dw c n ha d →ₗ[c.F] CoefSp Dw c n ha d :=
  if h : IsUnit γ then coefRep Dw c n ha d h.unit else 0
theorem coefAct_coe (g : GL (Fin n) E) :
    coefAct Dw c n ha d (g : Matrix (Fin n) (Fin n) E) = coefRep Dw c n ha d g := by
  unfold coefAct
  rw [dif_pos g.isUnit, IsUnit.unit_of_val_units]
def vacChar (γ : Matrix (Fin n) (Fin n) E) : c.F := ∏ τ : Psi H, embPsi c τ γ.det ^ (-(d τ))
def coefLat : Submodule (𝓞 c.F) (CoefSp Dw c n ha d) :=
  nabAtr (embPsi c) (lamP Dw n ha d) (Formalism.L2.Pj.stdLat E n)
theorem natW_anti {N : ℕ} (lam : DomWeight N) : Antitone lam.natW := by
  intro i j hij
  have := lam.anti hij
  unfold DomWeight.natW
  exact Int.toNat_le_toNat (by omega)
theorem ten_extremal_mem {K ι : Type} [Field K] [Fintype ι] {N : ℕ} (lam : ι → DomWeight N) :
    ten (fun τ => extremal K N (lam τ)) ∈ VV K lam :=
  Submodule.subset_span
    ⟨fun τ => extremal K N (lam τ), fun τ => Formalism.GradedWeylDivisibility.hwMem K N N le_rfl _ (natW_anti (lam τ)), rfl⟩
def extTen : CoefSp Dw c n ha d :=
  ⟨ten fun τ => extremal c.F n (lamP Dw n ha d τ), ten_extremal_mem _⟩
def TieAt (io : CoefSp Dw c n ha d →ₗ[c.F] MvPolynomial (LtN Dw n) c.F) : Prop :=
  IoLF (Dw := Dw) c a io (coefAct Dw c n ha d) (vacChar c n d) (coefLat Dw c n ha d) (extTen Dw c n ha d)
    (pG (Dw := Dw) c a n)
open Classical in

def ioMap : CoefSp Dw c n ha d →ₗ[c.F] MvPolynomial (LtN Dw n) c.F :=
  if h : ∃ io, TieAt Dw c n ha d io then h.choose else 0
def LFTieAt : Prop := Dw.p + Dw.q ≤ n → ∃ io, TieAt Dw c n ha d io
def LFTieUniqueAt : Prop := ∀ io io', TieAt Dw c n ha d io → TieAt Dw c n ha d io' → io = io'
end GlobalTheory.IndefiniteRowSideFullHecke.CoefficientSpaceWeights
namespace GlobalTheory.IndefiniteRowSideFullHecke.CoefficientSpaceWeights
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor NumberField
def LFTie : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (l : Level H) (Dw : Datum H)
    (c : Coeff l) (n : ℕ) (a : (E →+* ℂ) × ℕ → ℕ) (ha : IsPartFam Dw a) (d : Psi H → ℤ), LFTieAt Dw c n ha d
def LFTieUnique : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (l : Level H) (Dw : Datum H)
    (c : Coeff l) (n : ℕ) (a : (E →+* ℂ) × ℕ → ℕ) (ha : IsPartFam Dw a) (d : Psi H → ℤ), LFTieUniqueAt Dw c n ha d
def LFTieWeil : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (l : Level H) (Dw : Datum H)
    (c : Coeff l) (n : ℕ) (a : (E →+* ℂ) × ℕ → ℕ) (ha : IsPartFam Dw a) (e : Psi H → ℤ),
    Odd (Dw.p + Dw.q) → LFTieAt Dw c n ha (dTw Dw e)
example {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {l : Level H}
    (Dw : Datum H) (c : Coeff l) (n : ℕ) {a : (E →+* ℂ) × ℕ → ℕ} (ha : IsPartFam Dw a) (d : Psi H → ℤ) :
    coefAct Dw c n ha d 1 = 1 ∧ vacChar c n d 1 = 1 := by
  refine ⟨?_, by simp [vacChar]⟩
  have := coefAct_coe Dw c n ha d 1
  rw [map_one] at this
  simpa using this
end GlobalTheory.IndefiniteRowSideFullHecke.CoefficientSpaceWeights


