-- Prove2me | solution 1 for GlobalTheory.LatticeBetaCompare.selfDual_of_inGenus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:58:19.80094+00:00
-- url     : https://prove2.me/submissions/c3802987-e68e-46cd-82e1-b6511e5aa3e9

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_ad.hex_e5.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_ReflexNormIndexIdeal
import Definitions.hex_13.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMulMemOfMemSpan
import Definitions.hex_9d.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsCoeEqSpanDetOfIntVecLe
import Definitions.hex_e5.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MultAddMultConjugate
import Theorems.hex_62.hex_5d.Thm_GlobalTheory_LatticeBetaCompare_mem_of_forall_prime
import Theorems.hex_b8.hex_af.Thm_GlobalTheory_LatticeBetaCompare_stdForm_nsmul
import Theorems.hex_e7.hex_64.Thm_GlobalTheory_LatticeBetaCompare_selfDual_map
import Theorems.hex_c6.hex_b2.Thm_GlobalTheory_GenusLatCompare_exists_uniform
import Theorems.hex_14.hex_e1.Thm_GlobalTheory_IndefiniteRowSideFullHecke_AdmissibleHarmonicLattice_std_selfDual


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LatticeBetaCompare
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.AdmissibleHarmonicLattice GlobalTheory.IndefiniteRowSideFullHecke.ReflexNormIndexIdeal GlobalTheory.GenusLatCompare
open scoped nonZeroDivisors Pointwise
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {H : Host E} (Dw : Datum H) {l : Level H} (c : Coeff l)
variable {Dw c}
variable (Dw c)
namespace GlobalTheory.LatticeBetaCompare
theorem _root_.solution {Λ : Lat E n} (h : Λ.InGenus) : Λ.SelfDual := by
  intro x
  constructor
  · intro hx y hy
    refine mem_of_forall_prime (algebraMap (𝓞 E) E).range.toAddSubgroup _ fun p hp => ?_
    obtain ⟨γ, hγ, h1, -⟩ := h p hp
    obtain ⟨k, hk, hx⟩ := h1 x hx
    obtain ⟨k', hk', hy⟩ := h1 y hy
    refine ⟨k * k', fun hd => (hp.dvd_mul.1 hd).elim hk hk', ?_⟩
    rw [← stdForm_nsmul]
    exact (selfDual_map std_selfDual hγ _).1 hx _ hy
  · intro hx
    refine mem_of_forall_prime Λ.L.toAddSubgroup _ fun p hp => ?_
    obtain ⟨γ, hγ, -, h2⟩ := h p hp
    obtain ⟨k, hk, h3⟩ := exists_uniform hp ((Lat.std E n).map γ).fg h2
    have : k • x ∈ ((Lat.std E n).map γ).L := (selfDual_map std_selfDual hγ _).2 fun y hy => by
      have e : stdForm (k • x) y = stdForm x (k • y) := by
        have e1 := stdForm_nsmul k 1 x y
        have e2 := stdForm_nsmul 1 k x y
        rw [one_smul, mul_one] at e1
        rw [one_smul, one_mul] at e2
        rw [e1, e2]
      rw [e]
      exact hx _ (h3 y hy)
    refine ⟨k * k, fun hd => (hp.dvd_mul.1 hd).elim hk hk, ?_⟩
    rw [mul_smul]
    exact h3 _ this
end GlobalTheory.LatticeBetaCompare
