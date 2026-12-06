-- Prove2me | solution 1 for GlobalTheory.TwBridge.Model.om_agree
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:22:45.93754+00:00
-- url     : https://prove2.me/submissions/da8d098e-87c9-4fb5-9049-906fbd5822d8

import Mathlib
import Definitions.hex_3b.hex_86.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EntryAgree
import Definitions.hex_70.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RanksFourToFrame
import Definitions.hex_0a.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ResiduesOfCompletionAtPrimeWithUniformizer
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_38.hex_01.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsGLExistsUnique
import Theorems.hex_62.hex_61.Thm_GlobalTheory_TwBridge_Model_det_toLoc
import Theorems.hex_1b.hex_8c.Thm_GlobalTheory_TwBridge_Model_mu_agree
import Theorems.hex_42.hex_46.Thm_GlobalTheory_TwBridge_Model_nabs_agree
import Theorems.hex_7a.hex_4e.Thm_GlobalTheory_TwBridge_Model_toLoc_eq
import Theorems.hex_94.hex_26.Thm_GlobalTheory_TwBridge_Model_toLoc_mul
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.TwBridge GlobalTheory.TwBridge.Model
open GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymBridge GlobalTheory.SymTieExists
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S₀ : Set ℕ}
  (mu : Tup X.F X.E X.K S₀) (cst : LocCst X (rowSG Pr sel mu)) (σ₀ : X.K →+* ℂ) (P : rowSG Pr sel mu)
  {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (ι : X.E →+* k)
  (s : ℕ) (W : TwData k)
theorem solution (h : AtTwist (R := R) sel mu cst σ₀ P ι s W) (hok : cst.Ok) (j c c' : ℕ) (hj : j < R.m)
    (e' : XIx (Fin R.k) (Fin R.t) j ⊕ Fin c' ≃ Fin (R.N j + cOf R j))
    (e : XIx (Fin R.k) (Fin R.t) (j + 1) ⊕ Fin c ≃ Fin (R.N (j + 1) + cOf R (j + 1)))
    (a : AutY X R j) (b : AutY X R (j + 1)) (g : GL _ k) (g' : GL _ k) (hg : g.val = toLoc ι e' e' a.toLinearMap)
    (hg' : g'.val = toLoc ι e e b.toLinearMap) (Φ : Matrix _ _ k → ℂ) (ΦE : Loc.SF X.E X.K _ _)
    (hΦ : ∀ x, Φ (toLoc ι e e' x) = σ₀ (ΦE x)) (x) :
    om ((W.T s R).mu (j + 1)) g g' Φ (toLoc ι e e' x) =
      sgn sel mu P W a (R.N (j + 1) + cOf R (j + 1)) * sgn sel mu P W b (R.N j + cOf R j) *
        σ₀ (Loc.om (muAt Ch sel mu cst j P) (LocE.vP P.1 (qOf P.1)) (cst.sq P) a b ΦE x) := by
  have d := det_toLoc ι e' a g hg
  have d' := det_toLoc ι e b g' hg'
  have hi : (g'⁻¹).val = toLoc ι e e b.symm.toLinearMap := by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [hg', toLoc_mul, LinearEquiv.comp_symm, toLoc_eq]
    simp
  unfold om Loc.om sgn
  rw [hi, hg, toLoc_mul, toLoc_mul, hΦ, Units.val_inv_eq_inv_val, mu_agree Ch sel mu cst σ₀ P ι s W h j hj _ d,
    mu_agree Ch sel mu cst σ₀ P ι s W h j hj _ d', Fintype.card_congr e, Fintype.card_congr e', Fintype.card_fin, Fintype.card_fin,
    (nabs_agree sel mu cst σ₀ P ι s W h hok _ d _).1, (nabs_agree sel mu cst σ₀ P ι s W h hok _ d' _).2]
  simp only [map_mul, map_inv₀, LinearMap.comp_assoc]
  ring
