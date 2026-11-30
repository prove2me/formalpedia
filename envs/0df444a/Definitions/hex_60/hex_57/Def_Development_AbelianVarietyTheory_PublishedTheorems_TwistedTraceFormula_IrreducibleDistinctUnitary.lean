-- Prove2me | Definitions.hex_60.hex_57.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IrreducibleDistinctUnitary
-- name    : Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IrreducibleDistinctUnitary
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T08:33:31.231806+00:00
-- url     : https://prove2.me/theorems/6057935f-3037-48f3-908e-38cffff8eb25
-- title:
--   Irreducible Distinct Unitary
-- statement:
--   Definitions and structural lemmas for Irreducible Distinct Unitary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/IrreducibleDistinctUnitary.lean

import Mathlib
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_FiniteIntertwining
import Definitions.hex_41.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIrreducibleSmallRepUnitary
import Definitions.hex_97.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNeZeroMapEqZeroOfWeightNe
import Definitions.hex_5f.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntertwiningGlOfUnitary
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_bd.hex_07.Thm_Formalism_GradedWeylDivisibility_LFocks_sub_comp
import Theorems.hex_fe.hex_83.Thm_Formalism_GradedWeylDivisibility_LFocks_sub_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility GlobalTheory.Branching
open scoped DirectSum TensorProduct Kronecker Matrix
noncomputable section
namespace GlobalTheory.GLDuality
def matRep (n n' : ℕ) :
    Representation ℂ (GL (Fin n) ℂ × GL (Fin n') ℂ) (MvPolynomial (Fin n' × Fin n) ℂ) where
  toFun p := (sub ((p.2 : Matrix (Fin n') (Fin n') ℂ) ⊗ₖ (p.1 : Matrix (Fin n) (Fin n) ℂ))ᵀ).toLinearMap
  map_one' := by
    simp only [Prod.snd_one, Prod.fst_one, Units.val_one, Matrix.one_kronecker_one, Matrix.transpose_one,
      LFocks_sub_one]
    rfl
  map_mul' p q := by
    simp only [Prod.snd_mul, Prod.fst_mul, Units.val_mul, Matrix.mul_kronecker_mul, Matrix.transpose_mul]
    rw [← LFocks_sub_comp]
    rfl
abbrev Part (m : ℕ) : Type := {a : Fin m → ℕ // Antitone a}
def pad {m : ℕ} (N : ℕ) (a : Part m) : DomWeight N where
  w i := (rowNu (r := N) a.1 i : ℕ)
  anti i j hij := by
    have hij' : i.val ≤ j.val := hij
    simp only [rowNu, Nat.cast_le]
    split_ifs with h1 h2
    · exact a.2 (show (⟨i.val, h2⟩ : Fin m) ≤ ⟨j.val, h1⟩ from hij')
    · omega
    · exact Nat.zero_le _
    · exact le_rfl
section Along
variable {H H' : Type} [Group H] [Group H'] {n n' : ℕ} (ι : H →* GL (Fin n) ℂ) (ι' : H' →* GL (Fin n') ℂ)
def polyRep : Representation ℂ (H × H') (MvPolynomial (Fin n' × Fin n) ℂ) := (matRep n n').comp (ι.prodMap ι')
def pieceRep (a : Part (min n n')) :
    Representation ℂ (H × H') (nablaSq ℂ n (pad n a) ⊗[ℂ] nablaSq ℂ n' (pad n' a)) :=
  Representation.tprod ((smallRep ι (pad n a)).comp (MonoidHom.fst H H'))
    ((smallRep ι' (pad n' a)).comp (MonoidHom.snd H H'))
def IrreducibleDistinct (m : ℕ) : Prop :=
  (∀ a : Part m, (smallRep ι (pad n a)).IsIrreducible) ∧
    ∀ a b : Part m, Nonempty ((smallRep ι (pad n a)).Equiv (smallRep ι (pad n b))) → a = b
def DualAlong : Prop :=
  Nonempty ((Representation.directSum fun a : Part (min n n') => pieceRep ι ι' a).Equiv (polyRep ι ι')) ∧
    IrreducibleDistinct ι (min n n') ∧ IrreducibleDistinct ι' (min n n')
end Along
end GlobalTheory.GLDuality
namespace GlobalTheory.Published
open GlobalTheory.GLDuality
def GLHoweDuality : Prop :=
  ∀ n n' : ℕ, 1 ≤ n → 1 ≤ n' →
    DualAlong (MonoidHom.id (GL (Fin n) ℂ)) (MonoidHom.id (GL (Fin n') ℂ)) ∧
      DualAlong (unitaryIncl n) (unitaryIncl n')
end GlobalTheory.Published


