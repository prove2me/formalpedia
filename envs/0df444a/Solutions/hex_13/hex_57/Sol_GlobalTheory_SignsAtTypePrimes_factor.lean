-- Prove2me | solution 1 for GlobalTheory.SignsAtTypePrimes.factor
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T06:01:15.388536+00:00
-- url     : https://prove2.me/submissions/aa949d62-399b-4dbf-8f5a-6c229929d5c4

import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_42.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StandardAddCharPlaceIdempotentDivPrime
import Definitions.hex_5a.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnCharacterReductionEqExp
import Definitions.hex_11.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockVectorsKilledHeisenbergAverageIsotropic
import Definitions.hex_5e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlaceChartOfSplitIdempotent
import Definitions.hex_9b.hex_b8.Def_Formalism_LocalToGlobal_Divisibility_PsiWeilOfAbsNorm
import Definitions.hex_0a.hex_92.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_SignsG
import Definitions.hex_21.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ParabolicCharacterEqProdSuperdiagonalSum
import Theorems.hex_71.hex_5b.Thm_Formalism_L2_DIV_absNorm_eq_of_res
import Theorems.hex_7e.hex_a2.Thm_Formalism_L2_DIV_psiTxt_apply
import Theorems.hex_cc.hex_6b.Thm_Formalism_L2_DIV_res_unique
import Theorems.hex_e0.hex_6b.Thm_GlobalTheory_IdemModTwo_isSplitIdem_iff
import Theorems.hex_cb.hex_28.Thm_GlobalTheory_Mem_TypePrimes_Red_absNorm_and_unram
import Theorems.hex_98.hex_09.Thm_GlobalTheory_Mem_TypePrimes_Red_exists_hostXi0_inverse_integer
import Theorems.hex_72.hex_c5.Thm_GlobalTheory_SignsAtTypePrimes_psiV_alg
import Theorems.hex_f9.hex_5d.Thm_GlobalTheory_SignsAtTypePrimes_psiV_int
import Theorems.hex_28.hex_dd.Thm_GlobalTheory_SignsAtTypePrimes_val_le_of_lt_one
import Theorems.hex_de.hex_c0.Thm_GlobalTheory_SplitChart_chart_comp
import Theorems.hex_b6.hex_76.Thm_GlobalTheory_SplitHecke_isInt_Ov
import Theorems.hex_5b.hex_07.Thm_GlobalTheory_ThetaSupport_char_trace
import Theorems.hex_20.hex_a0.Thm_GlobalTheory_ThetaSupport_psiV_add
import Theorems.hex_70.hex_38.Thm_GlobalTheory_ThetaSupport_val_lt_one_of_mem
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open IsDedekindDomain HeightOneSpectrum IsLocalRing WithZero NumberField Filter Topology
noncomputable section
namespace Formalism.BasicNotions.Examples₂
section Residue
variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K] (v : HeightOneSpectrum R)
local notation "Ov" => v.adicCompletionIntegers K
local notation "Kv" => v.adicCompletion K
end Residue
end Formalism.BasicNotions.Examples₂
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section RedLemmas
variable {E : Type} [Field E] [NumberField E]
end RedLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section RedLemmas
variable {E : Type} [Field E] [NumberField E]
end RedLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section RedLemmas
variable {E : Type} [Field E] [NumberField E]
end RedLemmas
end Formalism.L2.Col
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
namespace GlobalTheory.SignsAtTypePrimes
variable {D : D7}
theorem core (ψ : AddChar (AF D.host.F) ℂ) (hψ : IsStdChar D ψ (-1)) (k : Fin 2) {PP : Pl D.host.E}
    (res : kP PP ≃+* ZMod (D.host.g k)) (χ : AddChar (kP PP) D.what₂.LL)
    (hχ : ∀ c, D.what₂.embLL (χ c) = psiTxt D res c) (hχ1 : χ ≠ 1) {e : AE D}
    (he : Formalism.L2.NTheta.IsIdemAt e PP) (c : kP PP) :
    D.what₂.embLL (χ c) = Formalism.IndefR.Mi.psiAt ψ e
      (((Ideal.absNorm PP.asIdeal : ℕ) : D.host.E)⁻¹ * ((Formalism.IndefR.Mi.liftRes PP c : 𝓞 D.host.E) : D.host.E)) := by
  classical
  obtain ⟨t, ht⟩ := GlobalTheory.Mem.TypePrimes.Red.exists_hostXi0_inverse_integer D.host
  have hN : Ideal.absNorm PP.asIdeal = D.host.g k := absNorm_eq_of_res D res
  have hgp := D.host.g_prime k
  have hE0 : ∀ s r : 𝓞 D.host.E, (s : D.host.E) * D.host.xi0 = (r : D.host.E) → s = r * t := fun s r h => by
    apply Subtype.ext
    show (s : D.host.E) = (r : D.host.E) * (t : D.host.E)
    rw [← h, mul_assoc, ht, mul_one]

  have htP : t ∉ PP.asIdeal := by
    intro htP
    apply hχ1
    ext c'
    have hx : xiBar D PP = 0 := by
      unfold xiBar Formalism.L2.Col.redP
      rw [dif_neg]
      rintro ⟨_, r, s, hs, hsa, _⟩
      apply hs
      rw [hE0 s r hsa]
      exact Ideal.mul_mem_left _ _ htP
    have h1 := hχ c'
    rw [psiTxt_apply, hx, zero_mul, map_zero, AddChar.map_zero_eq_one, ← map_one D.what₂.embLL] at h1
    rw [AddChar.one_apply]
    exact D.what₂.embLL.injective h1
  haveI : PP.asIdeal.IsMaximal := PP.isMaximal
  obtain ⟨c0, hc0⟩ := Ideal.Quotient.exists_inv (I := PP.asIdeal) (a := Ideal.Quotient.mk PP.asIdeal t)
    (by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem])
  have hxi : xiBar D PP = c0 :=
    Formalism.L2.Col.redP_eq PP (r := 1) (s := t) htP (by rw [map_one, mul_comm]; exact ht) (by rw [map_one]; exact hc0)

  set b : ℤ := (((res (xiBar D PP * c)).val : ℕ) : ℤ) with hbdef
  have hb : xiBar D PP * c = (b : kP PP) := by
    apply res.injective
    rw [map_intCast, hbdef, Int.cast_natCast, ZMod.natCast_zmod_val]

  rw [hχ c, psiTxt_apply, hb, map_intCast, ZMod.stdAddChar_coe]

  obtain ⟨v, hv⟩ := (GlobalTheory.IdemModTwo.isSplitIdem_iff e).1 he.1
  have hπ := GlobalTheory.SplitChart.chart_comp hv
  set π := GlobalTheory.SplitChart.comp hv with hπdef
  unfold Formalism.IndefR.Mi.psiAt
  rw [GlobalTheory.ThetaSupport.char_trace ψ hv, ← hπdef]
  set f : D.host.E →+* Fv D.host.F v := π.comp (incA D) with hf
  set L : 𝓞 D.host.E := Formalism.IndefR.Mi.liftRes PP c with hL
  have hLc : Ideal.Quotient.mk PP.asIdeal L = c := Function.surjInv_eq Ideal.Quotient.mk_surjective c

  have hgPP : ((D.host.g k : ℕ) : 𝓞 D.host.E) ∈ PP.asIdeal := by
    have := Ideal.absNorm_mem PP.asIdeal
    rwa [hN] at this
  have hfg : f ((D.host.g k : ℕ) : D.host.E) = algebraMap D.host.F (Fv D.host.F v) ((D.host.g k : 𝓞 D.host.F) : D.host.F) := by
    rw [map_natCast]; simp
  have hgv1 : Valued.v (f ((D.host.g k : ℕ) : D.host.E)) < 1 := by
    have := GlobalTheory.ThetaSupport.val_lt_one_of_mem he hπ hgPP
    simpa using this
  have hgv : ((D.host.g k : ℕ) : 𝓞 D.host.F) ∈ v.asIdeal := by
    rw [hfg, Examples₂.adicCompl_val_algebraMap] at hgv1
    exact (HeightOneSpectrum.valuation_lt_one_iff_mem (K := D.host.F) v _).1 hgv1
  obtain ⟨hNv, hsq⟩ := GlobalTheory.Mem.TypePrimes.Red.absNorm_and_unram (F := D.host.F) (E := D.host.E) hgp (D.nd.g_split k) v hgv

  have hgFv : ((D.host.g k : ℕ) : Fv D.host.F v) = algebraMap D.host.F (Fv D.host.F v) ((D.host.g k : 𝓞 D.host.F) : D.host.F) := by
    simp
  have hgne : ((D.host.g k : ℕ) : Fv D.host.F v) ≠ 0 := by
    rw [hgFv]
    exact (map_ne_zero _).2 (by exact_mod_cast hgp.ne_zero)
  have hgval : WithZero.exp (-1 : ℤ) ≤ Valued.v ((D.host.g k : ℕ) : Fv D.host.F v) := by
    rw [hgFv, Examples₂.adicCompl_val_algebraMap, HeightOneSpectrum.valuation_of_algebraMap]
    have hlow : ¬ v.intValuation ((D.host.g k : ℕ) : 𝓞 D.host.F) ≤ WithZero.exp (-((2 : ℕ) : ℤ)) :=
      fun h => hsq ((HeightOneSpectrum.intValuation_le_pow_iff_mem v _ 2).1 h)
    have hne : v.intValuation ((D.host.g k : ℕ) : 𝓞 D.host.F) ≠ 0 :=
      HeightOneSpectrum.intValuation_ne_zero v _ (by exact_mod_cast hgp.ne_zero)
    rw [← WithZero.exp_log hne] at hlow ⊢
    rw [WithZero.exp_le_exp] at hlow ⊢
    push_cast at hlow
    omega

  have ht0 : t ≠ 0 := fun h => by rw [h] at ht; simp at ht
  have hxit : D.host.xi0 = (t : D.host.E)⁻¹ := eq_inv_of_mul_eq_one_left ht
  have hξ : Valued.v (f D.host.xi0) ≤ 1 := by
    have h1 : Formalism.L2.Theta.finPart D (e * incA D ((t : D.host.E)⁻¹)) ∈ intAE D := by
      by_contra hc
      exact htP ((he.2 t ht0).2 hc)
    have h2 := GlobalTheory.SplitHecke.isInt_Ov.1 ((hπ.2.2.2 _).1 h1)
    rw [← hxit] at h2
    exact (HeightOneSpectrum.mem_adicCompletionIntegers _ _ v).1 h2

  have hy : L - (b : 𝓞 D.host.E) * t ∈ PP.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hLc, map_intCast, ← hb, hxi]
    linear_combination (-c) * hc0
  have hft : f D.host.xi0 * f (t : D.host.E) = 1 := by rw [← map_mul, ht, map_one]
  have hXv : Valued.v (f D.host.xi0 * f (L : D.host.E) - (b : Fv D.host.F v)) < 1 := by
    have h1 := GlobalTheory.ThetaSupport.val_lt_one_of_mem he hπ hy
    have e1 : f D.host.xi0 * f (L : D.host.E) - (b : Fv D.host.F v) =
        f D.host.xi0 * π (incA D ((L - (b : 𝓞 D.host.E) * t : 𝓞 D.host.E) : D.host.E)) := by
      change _ = f D.host.xi0 * f ((L - (b : 𝓞 D.host.E) * t : 𝓞 D.host.E) : D.host.E)
      have hb' : f (((b : 𝓞 D.host.E)) : D.host.E) = (b : Fv D.host.F v) := by
        rw [show (((b : 𝓞 D.host.E)) : D.host.E) = (b : D.host.E) from map_intCast (algebraMap (𝓞 D.host.E) D.host.E) b,
          map_intCast]
      push_cast
      rw [map_sub, map_mul, hb']
      linear_combination (b : Fv D.host.F v) * hft
    rw [e1, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hξ) h1
  have hint : (f D.host.xi0 * f (L : D.host.E) - (b : Fv D.host.F v)) / ((D.host.g k : ℕ) : Fv D.host.F v) ∈
      v.adicCompletionIntegers D.host.F := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_div₀]
    have hpos : 0 < Valued.v ((D.host.g k : ℕ) : Fv D.host.F v) := lt_of_lt_of_le (by simp) hgval
    rw [div_le_one₀ hpos]
    exact (val_le_of_lt_one _ hXv).trans hgval
  have hsplit : π (incA D (D.host.xi0 * (((Ideal.absNorm PP.asIdeal : ℕ) : D.host.E)⁻¹ * (L : D.host.E)))) =
      algebraMap D.host.F (Fv D.host.F v) ((b : D.host.F) / ((D.host.g k : ℕ) : D.host.F)) +
        (f D.host.xi0 * f (L : D.host.E) - (b : Fv D.host.F v)) / ((D.host.g k : ℕ) : Fv D.host.F v) := by
    change f (D.host.xi0 * (((Ideal.absNorm PP.asIdeal : ℕ) : D.host.E)⁻¹ * (L : D.host.E))) = _
    rw [hN, map_mul, map_mul, map_inv₀, map_natCast, map_div₀, map_intCast, map_natCast]
    field_simp
    ring
  rw [hsplit, GlobalTheory.ThetaSupport.psiV_add ψ hv, psiV_alg ψ hψ _ hgp v hNv hsq b, psiV_int ψ hψ v _ hint, mul_one]
end GlobalTheory.SignsAtTypePrimes
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
open GlobalTheory GlobalTheory.SignsAtTypePrimes
variable {D : D7}
theorem solution (ψ : AddChar (AF D.host.F) ℂ) (hψ : IsStdChar D ψ (-1)) (k : Fin 2) {PP PP' : Pl D.host.E}
    (h : PP = PP') (res : kP PP ≃+* ZMod (D.host.g k)) (iso : ZMod (D.host.g k) ≃+* kP PP')
    (χ : AddChar (kP PP) D.what₂.LL) (hχ : ∀ c, D.what₂.embLL (χ c) = psiTxt D res c) (hχ1 : χ ≠ 1) {e : AE D}
    (he : Formalism.L2.NTheta.IsIdemAt e PP') (s : ZMod (D.host.g k)) :
    D.what₂.embLL (χ (res.symm s)) = Formalism.IndefR.Mi.psiAt ψ e
      (((Ideal.absNorm PP'.asIdeal : ℕ) : D.host.E)⁻¹ * ((Formalism.IndefR.Mi.liftRes PP' (iso s) : 𝓞 D.host.E) : D.host.E)) := by
  subst h
  have hi : iso = res.symm := by
    have h1 := res_unique iso.symm res
    rw [← h1, RingEquiv.symm_symm]
  subst hi
  exact core ψ hψ k res χ hχ hχ1 he (res.symm s)
