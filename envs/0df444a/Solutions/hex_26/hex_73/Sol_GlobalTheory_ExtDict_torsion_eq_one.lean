-- Prove2me | solution 1 for GlobalTheory.ExtDict.torsion_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T22:29:48.002616+00:00
-- url     : https://prove2.me/submissions/1f6359a1-5480-4e72-a57f-b17848f00ec8

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicTowerLevelGeneratorProperties
import Definitions.hex_fe.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemFixingSubgroupMaxUnramifiedOfMemLocalGalois
import Theorems.hex_8f.hex_92.Thm_GlobalTheory_ExtDict_exists_level
import Theorems.hex_cd.hex_52.Thm_GlobalTheory_ExtDict_cyclotomicTowerLevelGaloisSubgroup_le_fixingUnramified
import Theorems.hex_d5.hex_01.Thm_GlobalTheory_Cyc_cyc_basic
import Theorems.hex_8a.hex_fd.Thm_GlobalTheory_Cyc_gen_dense


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ExtDict
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.ExtDict
theorem _root_.solution (act : GQ l →* (PadicComplex l ≃+* PadicComplex l)) (χ : GQ l →* ℚ_[l]ˣ)
    (hact : IsActC act) (hχ : IsCyc χ) (K : FinExt l) (j : ℕ) (hj : Lev l j) (g : GQ l)
    (hg : g ∈ Gj K j) (k : ℕ) (hk : 0 < k) (h : χ g ^ k = 1) : χ g = 1 := by
  by_contra hne
  have hl : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have hb := (cyc_basic l χ hχ).2.2 K g (cyclotomicTowerLevelGaloisSubgroup_le_fixingUnramified K j hg)
  have hne' : (χ g : ℚ_[l]) - 1 ≠ 0 := fun h0 => hne (Units.ext (sub_eq_zero.1 h0))
  obtain ⟨j', hj', e⟩ := exists_level _ hne' j ((hb.1 j).1 hg)
  have hL : Lev l j' := ⟨hj.1.trans hj', fun h2 => (hj.2 h2).trans hj'⟩
  have hgen : IsGen χ K j' g := ⟨(hb.1 j').2 e.le, e⟩
  have hp := ((gen_dense l act χ hact hχ K j' hL).2 g hgen).1
  obtain ⟨b, b', hbb, heq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun b : ℕ => (⟨l ^ b % k, Nat.mod_lt _ hk⟩ : Fin k))
  have h1 : l ^ b % k = l ^ b' % k := congrArg Fin.val heq
  have h2 : χ (g ^ l ^ b) = χ (g ^ l ^ b') := by
    rw [map_pow, map_pow, pow_eq_pow_mod _ h, h1, ← pow_eq_pow_mod _ h]
  have h3 := (hp b).2
  rw [h2, (hp b').2] at h3
  have := zpow_right_injective₀ (by linarith) hl.ne' h3
  omega
end GlobalTheory.ExtDict
