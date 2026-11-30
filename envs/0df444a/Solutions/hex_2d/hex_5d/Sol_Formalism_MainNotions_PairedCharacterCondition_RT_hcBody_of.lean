-- Prove2me | solution 1 for Formalism.MainNotions.PairedCharacterCondition.RT.hcBody_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:42:12.981639+00:00
-- url     : https://prove2.me/submissions/46ee1b84-4744-4c95-9de1-67913f14735b

import Definitions.hex_55.hex_7d.Def_Formalism_SharpRestriction_LevelLetterCocycles_PairedCharacterCondition
import Definitions.hex_8c.hex_ef.Def_Formalism_PadicSubsetSums_CentralIdempotents_GaloisConjCentralIdempotent
import Definitions.hex_3a.hex_4f.Def_Formalism_PadicSubsetSums_CentralIdempotents_HCDisjointO
import Definitions.hex_2c.hex_96.Def_Formalism_SharpRestriction_LevelLetterCocycles_FourthHypothesisOfLifting
import Theorems.hex_b0.hex_e5.Thm_Formalism_MainNotions_PairedCharacterCondition_RT_repIso_symm
import Theorems.hex_61.hex_3a.Thm_Formalism_MainNotions_PairedCharacterCondition_RT_repIso_trans
import Theorems.hex_9f.hex_da.Thm_Formalism_MainNotions_PairedCharacterCondition_RT_isConstituent_of_repIso
import Theorems.hex_2c.hex_15.Thm_Formalism_MainNotions_PairedCharacterCondition_RT_twoBlock_surj
import Theorems.hex_d9.hex_b2.Thm_Formalism_MainNotions_PairedCharacterCondition_RT_repIso_of_transp
import Theorems.hex_ed.hex_80.Thm_Formalism_MainNotions_PairedCharacterCondition_RT_lab_castIrr
import Theorems.hex_52.hex_fe.Thm_Formalism_MainNotions_PairedCharacterCondition_RT_castIrr_inj
import Theorems.hex_19.hex_76.Thm_Formalism_MainNotions_PairedCharacterCondition_RT_lab_zero
import Theorems.hex_c9.hex_5b.Thm_Formalism_MainNotions_PairedCharacterCondition_RT_ofIrr_inj
import Theorems.hex_87.hex_76.Thm_Formalism_MainNotions_PairedCharacterCondition_RT_irr_zero_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.PairedCharacterCondition Formalism.MainNotions.PairedCharacterCondition.RT
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
  Polynomial CategoryTheory Formalism.MainNotions.PairedCharacterCondition
open Formalism.IrreducibleCountingLemmas.TYPES
variable {g : ℕ} [Fact g.Prime] {C : LabelConv (ZMod g)} {O : LabelMap (ZMod g) C} {L : LzData g}
namespace Formalism.MainNotions.PairedCharacterCondition.RT
theorem _root_.solution (T : LzTie O L) (hL : HCLabelO O) (hM : LabelMulO O) (hT : TranspO O)
    (hD : HCDisjointO O) : HCBody L := by
  intro a b τ τ'
  rcases Nat.eq_zero_or_pos b with hb | hb
  · subst hb
    have h0 : L.lab τ' = 1 := lab_zero L τ'
    refine ⟨fun σ hσ => ?_, fun _ => ⟨⟨τ, T.hc_zero_right τ τ'⟩, fun τ₁ τ₁' _ _ he => ?_⟩⟩
    · have h1 := hσ
      rw [T.hc_zero_right τ τ'] at h1
      have h2 := (L.cons_ofIrr τ σ).1 h1
      rw [h0, mul_one]
      exact congrArg L.lab h2
    · rw [T.hc_zero_right, T.hc_zero_right] at he
      exact ⟨ofIrr_inj L he, irr_zero_eq L _ _⟩
  rcases Nat.eq_zero_or_pos a with ha | ha
  · subst ha
    have h0 : L.lab τ = 1 := lab_zero L τ
    refine ⟨fun σ hσ => ?_, fun _ => ⟨⟨_, T.hc_zero_left τ τ'⟩, fun τ₁ τ₁' _ _ he => ?_⟩⟩
    · have h1 := hσ
      rw [T.hc_zero_left τ τ'] at h1
      have h2 := (L.cons_ofIrr _ _).1 h1
      rw [h2, h0, one_mul, lab_castIrr]
    · rw [T.hc_zero_left, T.hc_zero_left] at he
      exact ⟨irr_zero_eq L _ _, castIrr_inj L _ (ofIrr_inj L he)⟩
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  have hsurj := twoBlock_surj ha hb
  have hpair : ∀ (τ₀ : L.Irr a) (τ₀' : L.Irr b) (c : Fin 2),
      Simple (pairRep (T.rep τ₀) (T.rep τ₀') c) ∧
        HasLabelO O (pairRep (T.rep τ₀) (T.rep τ₀') c) (![L.lab τ₀, L.lab τ₀'] c) := by
    intro τ₀ τ₀' c
    match c with
    | 0 => exact ⟨(hT (blk0 a b).symm (T.rep τ₀)).1 (T.rep_simple τ₀),
        (hT (blk0 a b).symm (T.rep τ₀)).2 _ (T.lab_eq τ₀ ha1)⟩
    | 1 => exact ⟨(hT (blk1 a b).symm (T.rep τ₀')).1 (T.rep_simple τ₀'),
        (hT (blk1 a b).symm (T.rep τ₀')).2 _ (T.lab_eq τ₀' hb1)⟩
  refine ⟨fun σ hσ => ?_, fun hcop => ?_⟩
  · have h1 : IsConstituent (T.rep σ) (T.real (L.hc τ τ')).ρ := (T.cons_iff _ _).1 hσ
    have h2 := isConstituent_of_repIso h1 (T.real_hc τ τ' ha1 hb1)
    have h3 := hM (a + b) 2 (twoBlock (a + b) a) (pairRep (T.rep τ) (T.rep τ'))
      ![L.lab τ, L.lab τ'] (T.rep σ) hsurj (hpair τ τ') (T.rep_simple σ) h2
    have h4 := T.lab_eq σ (by omega)
    have h5 := (hL (a + b) (by omega) (T.rep σ) (T.rep_simple σ)).2 _ _ h4 h3
    rw [h5, Fin.prod_univ_two]
    all_goals rfl
  · obtain ⟨σ, hσs, hσi⟩ := (hD (a + b) (twoBlock (a + b) a) (pairRep (T.rep τ) (T.rep τ'))
      (pairRep (T.rep τ) (T.rep τ')) ![L.lab τ, L.lab τ'] hsurj
      (fun c => ⟨(hpair τ τ' c).1, (hpair τ τ' c).1, (hpair τ τ' c).2, (hpair τ τ' c).2⟩) hcop).1
    obtain ⟨τ₂, hτ₂⟩ := T.rep_surj σ hσs
    refine ⟨⟨τ₂, T.real_ext _ _ ?_⟩, fun τ₁ τ₁' e1 e2 he => ?_⟩
    · exact repIso_trans (repIso_trans (T.real_hc τ τ' ha1 hb1) (repIso_symm hσi))
        (repIso_trans hτ₂ (repIso_symm (T.real_ofIrr τ₂)))
    · have hp1 := hpair τ₁ τ₁'
      rw [e1, e2] at hp1
      have r1 := T.real_hc τ₁ τ₁' ha1 hb1
      rw [he] at r1
      have hiso := repIso_trans (repIso_symm (T.real_hc τ τ' ha1 hb1)) r1
      have hcc := (hD (a + b) (twoBlock (a + b) a) (pairRep (T.rep τ) (T.rep τ'))
        (pairRep (T.rep τ₁) (T.rep τ₁')) ![L.lab τ, L.lab τ'] hsurj
        (fun c => ⟨(hpair τ τ' c).1, (hp1 c).1, (hpair τ τ' c).2, (hp1 c).2⟩) hcop).2 hiso
      exact ⟨(T.rep_inj τ τ₁ (repIso_of_transp (ρ := T.rep τ) (ρ' := T.rep τ₁) (blk0 a b).symm
          (hcc 0))).symm,
        (T.rep_inj τ' τ₁' (repIso_of_transp (ρ := T.rep τ') (ρ' := T.rep τ₁') (blk1 a b).symm
          (hcc 1))).symm⟩
end Formalism.MainNotions.PairedCharacterCondition.RT
