-- Prove2me | solution 1 for GlobalTheory.EntryBridge.entry_agree
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:23:33.121271+00:00
-- url     : https://prove2.me/submissions/0cd2e8de-a287-4f72-9694-f11a40993afb

import Mathlib
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_af.hex_b8.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_ChainCounts
import Definitions.hex_93.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnfoldingIntegralEqFiniteSumOverNumberFieldStatement
import Definitions.hex_35.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymLevelTestFunctionsAgreeRationalPointsStatement
import Definitions.hex_91.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ResiduesOfCompletionAtPrimeWithUniformizerStatement
import Definitions.hex_60.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IdentityCosetEntryProportionalColumnDatum
import Theorems.hex_c7.hex_08.Thm_GlobalTheory_EntryBridge_omPhi_one
import Theorems.hex_8c.hex_36.Thm_GlobalTheory_EntryBridge_om_one_one
import Theorems.hex_4b.hex_cb.Thm_GlobalTheory_EntryBridge_phi_per
import Theorems.hex_cd.hex_4d.Thm_GlobalTheory_EntryBridge_phi_supp
import Theorems.hex_11.hex_70.Thm_GlobalTheory_EntryBridge_volN_one_ne
import Theorems.hex_ba.hex_52.Thm_GlobalTheory_StepData_Chain_ofType_regular
import Theorems.hex_51.hex_48.Thm_GlobalTheory_StepData_volNat_Cgrp_pos
import Theorems.hex_92.hex_e0.Thm_GlobalTheory_T_residues_of_completionAtPrimeWithUniformizer
import Theorems.hex_41.hex_9c.Thm_GlobalTheory_T_symLevelTestFunctions_agree_rationalPoints
import Theorems.hex_23.hex_70.Thm_GlobalTheory_T_unfoldingIntegral_eq_finiteSum_overNumberField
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
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.EntryBridge
theorem solution : ∀ (X : Fields) (Pr : Primes X) (R : Ranks) (Ch : Chars X Pr R.m) (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (S₀ : Set ℕ) (mu : Tup X.F X.E X.K S₀) (cst : LocCst X (rowSG Pr sel mu)) (σ₀ : X.K →+* ℂ) (P : rowSG Pr sel mu) (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (ι : X.E →+* k) (s : ℕ) (S : SymData k s R.k) [MeasurableSpace k] [BorelSpace k] (ν : Measure k), IsUnitVol ν → AtType Ch sel mu cst σ₀ P ι S → EntryAgree Ch sel mu cst σ₀ P ι S ν := by
  intro X Pr R Ch sel S₀ mu cst σ₀ P k _ _ _ _ ι s S _ _ ν hν hA
  intro j c h e' e he' he
  obtain ⟨-, -, -, -, hq, hu, -, -⟩ := GlobalTheory.T.residues_of_completionAtPrimeWithUniformizer X.E k P.1 (qOf P.1) ι S.ϖ hA.tie.compl S.unif
  haveI := hν.1
  have hm := hA.steps
  have hdeep := hA.deep
  have hcj : cOf R j = c + 1 + 1 := by unfold cOf; omega
  have hcj1 : cOf R (j + 1) = c + 1 := by unfold cOf; omega
  have hreg : (S.T (Fin R.t)).Regular := Chain.ofType_regular _ _ _ _ _
  obtain ⟨ho, hc, -⟩ := hreg.2.2 (j + 1) (c + 1) (by omega)
  have hvN := volNat_Cgrp_pos ν ho hc ((S.T (Fin R.t)).bas (j + 1) (c + 1) (by omega)) 1
  set V : X.K := Loc.volN X.K (Loc.Cbe (Jat (Pr := Pr) (R := R) cst.sharp (j + 1) P.1) (1 : AutY X R (j + 1)))
      (Loc.N1 X.E (R.N (j + 1)) (cOf R (j + 1)) ⊓ stabL X.E _ (lamYat (Pr := Pr) (R := R) (j + 1) P.1)) with hV
  set W : ℝ := volNat ν ((S.T (Fin R.t)).bas (j + 1) (c + 1) (by omega)) (Cgrp ((S.T (Fin R.t)).lev (j + 1) (c + 1) (by omega)).J 1) with hW
  have hvol : V ≠ 0 := by
    rw [hV, hA.sharp]; exact volN_one_ne (j + 1) hA.mem hu
  let E' : XIx (Fin R.k) (Fin R.t) j ⊕ Fin (c + 1 + 1) ≃ Fin (R.N j + cOf R j) :=
    (e'.sumCongr (Equiv.refl _)).trans (finSumFinEquiv.trans (finCongr (by rw [hcj])))
  let E : XIx (Fin R.k) (Fin R.t) (j + 1) ⊕ Fin (c + 1) ≃ Fin (R.N (j + 1) + cOf R (j + 1)) :=
    (e.sumCongr (Equiv.refl _)).trans (finSumFinEquiv.trans (finCongr (by rw [hcj1])))
  have hE'0 : IsOrd (yPos (fun a => (e' a).val) (R.N j)) E' := by
    rintro (a | a) <;> simp [E', yPos]
  have hE0 : IsOrd (yPos (fun a => (e a).val) (R.N (j + 1))) E := by
    rintro (a | a) <;> simp [E, yPos]
  have hf' : (fun a => (e' a).val) = xPos := funext he'
  have hf : (fun a => (e a).val) = xPos := funext he
  have hE' : IsOrd (yPos xPos (R.N j)) E' := hf' ▸ hE'0
  have hE : IsOrd (yPos xPos (R.N (j + 1))) E := hf ▸ hE0
  have hΦE := GlobalTheory.T.symLevelTestFunctions_agree_rationalPoints X.E X.K k P.1 (qOf P.1) ι σ₀ (psi0P Ch P.1) (chiP Ch P.1) s R.k S hA.tie
    R.t j (c + 1) (by omega) (R.N j) (cOf R j) (R.N (j + 1)) (cOf R (j + 1)) rfl rfl hcj hcj1 E' E hE' hE
  have hpsi : ∀ a, IntAt P.1 a → (S.ψ (ι (a / (qOf P.1 : X.E))) : ℂ) = σ₀ (cst.psi P (a / (qOf P.1 : X.E))) := by
    intro a ha
    rw [hA.tie.psi a ha, hA.psi0 a ha]
  have hsum := GlobalTheory.T.unfoldingIntegral_eq_finiteSum_overNumberField X.E X.K k P.1 (qOf P.1) ι S.ϖ σ₀ S.ψ ν (cst.psi P) hA.tie.compl S.unif S.cond hν hpsi
    (XIx (Fin R.k) (Fin R.t) j) (XIx (Fin R.k) (Fin R.t) (j + 1)) (c + 1) (R.N j) (cOf R j) (R.N (j + 1)) (cOf R (j + 1))
    cst.A cst.B (by omega) hcj hcj1 (by omega) hA.ok.B_pos e' e E' E hE'0 hE0 _ _ hΦE
    (fun x hx => phi_supp S (Fin R.t) j (c + 1) (by omega) x hx)
    (fun x y hy => phi_per S (Fin R.t) j (c + 1) (by omega) x y hy)
  have hrS : R.rS = S.ρ := by have := S.odd; unfold Ranks.rS; omega
  have hr : R.r = R.k + s + 1 := by unfold Ranks.r; omega
  refine ⟨((W⁻¹ : ℝ) : ℂ) / σ₀ V⁻¹, ?_, fun x => ?_⟩
  · exact div_ne_zero (by exact_mod_cast (inv_ne_zero hvN.ne')) ((map_ne_zero σ₀).2 (inv_ne_zero hvol))
  · have e1 : (S.T (Fin R.t)).entry S.ψ ν j c h 1 1 (toLoc ι e e' x) =
        ((W⁻¹ : ℝ) : ℂ) * opE S.ψ ν 1 ((S.T (Fin R.t)).Phi j (c + 1) (by omega)) (toLoc ι e e' x) := by
      simp only [Chain.entry, xi, flat, om_one_one]
      rfl
    have e2 : XiAt Ch sel mu cst j P 1 1 x = V⁻¹ * Loc.E1 (n' := R.N j) (c' := cOf R j) (n := R.N (j + 1)) (c := cOf R (j + 1))
        (cst.psi P) (LocE.valsQ X.E (qOf P.1) cst.A cst.B) (((qOf P.1 : X.K) ^ cst.B)⁻¹)
        (LocE.PhiGS (qOf P.1) (psi0P Ch P.1) (chiP Ch P.1) R.k S.ρ (R.k + s + 1) R.t (j + 1) (cOf R j) (R.N j)
          (cOf R (j + 1)) (R.N (j + 1))) x := by
      unfold XiAt E1at
      rw [omPhi_one Ch sel mu cst j P hq hu]
      unfold PhiAt
      rw [if_pos hA.mem, if_pos hA.sharp, hrS, hr]
    rw [e1, hsum x, e2, map_mul]
    have h1 : σ₀ V⁻¹ ≠ 0 := (map_ne_zero σ₀).2 (inv_ne_zero hvol)
    rw [div_mul_eq_mul_div, eq_div_iff h1]
    ring
