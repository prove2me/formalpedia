-- Prove2me | solution 1 for GlobalTheory.TwBridge.Model.nabs_agree
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:20:11.039232+00:00
-- url     : https://prove2.me/submissions/f3484872-8e73-4c31-a33e-a7c9e64a96fa

import Mathlib
import Definitions.hex_3b.hex_86.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EntryAgree
import Definitions.hex_70.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RanksFourToFrame
import Definitions.hex_0a.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ResiduesOfCompletionAtPrimeWithUniformizer
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_38.hex_01.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsGLExistsUnique
import Theorems.hex_3e.hex_34.Thm_GlobalTheory_SplitWeil_nabs_eq_one_of_valuation_eq_one
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_SplitWeil_nabs_uniformiser
import Theorems.hex_7e.hex_e0.Thm_GlobalTheory_SymBridge_ComplRes_q_ne_zero
import Theorems.hex_36.hex_88.Thm_GlobalTheory_SymBridge_ComplRes_resCard_eq
import Theorems.hex_7f.hex_42.Thm_GlobalTheory_SymBridge_ComplRes_v_eq_one_iff_red
import Theorems.hex_f9.hex_2c.Thm_GlobalTheory_SymBridge_ComplRes_v_unif_lt_one
import Theorems.hex_1a.hex_c5.Thm_GlobalTheory_TwBridge_Model_sg_sq
import Theorems.hex_ef.hex_db.Thm_GlobalTheory_TwBridge_Model_valuation_spec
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
theorem solution (h : AtTwist (R := R) sel mu cst σ₀ P ι s W) (hok : cst.Ok) {a : X.E} (u : kˣ) (hu : (u : k) = ι a) (n : ℕ) :
    ((nabs k u ^ ((n : ℝ) / 2) : ℝ) : ℂ) =
        W.sg ^ (LocE.vP P.1 (qOf P.1) a * n) * σ₀ (cst.sq P ^ (-LocE.vP P.1 (qOf P.1) a * n)) ∧
      ((nabs k u ^ (-(n : ℝ) / 2) : ℝ) : ℂ) =
        W.sg ^ (LocE.vP P.1 (qOf P.1) a * n) * σ₀ (cst.sq P ^ (LocE.vP P.1 (qOf P.1) a * n)) := by
  have ha : a ≠ 0 := fun h0 => u.ne_zero (by rw [hu, h0, map_zero])
  obtain ⟨h1, h2⟩ := valuation_spec sel mu cst σ₀ P ι s W h ha
  set z := LocE.vP P.1 (qOf P.1) a with hz
  have e : ((u * W.ϖ ^ (-z) : kˣ) : k) = ι (a / (qOf P.1 : X.E) ^ z) := by
    rw [map_div₀, map_zpow₀, ← h.compl.unif, ← hu]; simp [div_eq_mul_inv]
  have h4 := nabs_eq_one_of_valuation_eq_one (x := u * W.ϖ ^ (-z))
    (by rw [e]; exact (ComplRes.v_eq_one_iff_red h.compl W.unif h1).2 h2)
  have hlt := ComplRes.v_unif_lt_one W.unif
  have hirr : Irreducible (⟨W.ϖ, (Valuation.mem_integer_iff _ _).2 hlt.le⟩ : 𝒪[k]) := by
    rw [IsDiscreteValuationRing.irreducible_iff_uniformizer]
    ext x
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, Valuation.Integer.not_isUnit_iff_valuation_lt_one, W.unif,
      Ideal.mem_span_singleton, (Valuation.integer.integers (valuation k)).dvd_iff_le]
    rfl
  have h6 := nabs_uniformiser hirr (x := W.ϖ) rfl
  rw [ComplRes.resCard_eq h.compl W.unif] at h6
  have hq := ComplRes.q_ne_zero h.compl
  have hq0 : (0 : ℝ) < qOf P.1 := by
    exact_mod_cast Nat.pos_of_ne_zero fun h0 => hq (by rw [h0]; simp)
  have h7 : nabs k u = (qOf P.1 : ℝ) ^ (-z) := by
    have : nabs k (u * W.ϖ ^ (-z)) = nabs k u * nabs k W.ϖ ^ (-z) := by simp [nabs]
    rw [h4, h6, _root_.inv_zpow', neg_neg] at this
    rw [_root_.zpow_neg]
    exact eq_inv_of_mul_eq_one_left this.symm
  have hs := sg_sq sel mu cst σ₀ P ι s W h hok
  have hs0 : W.sg ≠ 0 := fun h0 => by simp [h0] at hs
  have key : ∀ t : ℤ, (((qOf P.1 : ℝ) ^ ((t : ℝ) / 2) : ℝ) : ℂ) = W.sg ^ t * σ₀ (cst.sq P ^ t) := fun t => by
    rw [map_zpow₀, h.sq, mul_zpow, ← mul_assoc, ← mul_zpow, ← pow_two, hs, _root_.one_zpow, one_mul, ← Complex.ofReal_zpow,
      Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_mul hq0.le]
    congr 2; ring
  have hneg : ∀ t : ℤ, W.sg ^ (-t) = W.sg ^ t := fun t => by
    rw [_root_.zpow_neg]
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← mul_zpow, ← pow_two, hs, _root_.one_zpow]
  constructor
  · rw [← hneg, ← neg_mul, ← key, h7, ← Real.rpow_intCast, ← Real.rpow_mul hq0.le]
    congr 2; push_cast; ring
  · rw [← key, h7, ← Real.rpow_intCast, ← Real.rpow_mul hq0.le]
    congr 2; push_cast; ring
