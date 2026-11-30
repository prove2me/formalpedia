-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.lifta_interN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:31:19.032874+00:00
-- url     : https://prove2.me/submissions/7cce63b5-cc5d-40c9-a986-fe6297335e3c

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Theorems.hex_0d.hex_f3.Thm_Formalism_MainNotions_LiftingTheory_lifta_interA
import Theorems.hex_3a.hex_59.Thm_P2M_Formalism_MainNotions_LiftingTheory_invariant_smul_mem_invariants__b63d35cf2682


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {ℓ : ℕ} [Fact ℓ.Prime] [Algebra ℤ_[ℓ] O]
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (h9 : P9π₀ W)
    (hm : Formalism.MainNotions.DeltaInvariantLattices.wachModuleOverLetters W T W.π₀) (x : W.DD T) (hx : x ∈ W.NΔ T)
    (hπ : ∃ m ∈ W.N T, x = (letπ : LetA O n) • m) : ∃ x' ∈ W.NΔ T, x = W.π₀ • x' := by
  obtain ⟨⟨r, b, hb, huniq, hΔ⟩, -⟩ := hm
  obtain ⟨m, hmN, hxm⟩ := hπ
  obtain ⟨a, haΔ, hxa⟩ := hΔ x hx
  obtain ⟨c, hmc, -⟩ := huniq m hmN
  obtain ⟨a', -, ha'⟩ := huniq x hx.1
  have e1 : a = a' := ha' a hxa
  have e2 : (fun j => (letπ : LetA O n) * c j) = a' := by
    apply ha'
    show x = ∑ j, ((letπ : LetA O n) * c j) • b j
    rw [hxm, hmc, Finset.smul_sum]
    exact Finset.sum_congr rfl (fun j _ => by rw [mul_smul])
  have e3 : ∀ j, a j = letπ * c j := fun j => by rw [e1, ← e2]
  have : ∀ j, ∃ b' ∈ W.AΔ, a j = W.π₀ * b' := fun j => lifta_interA W h9 (a j) (haΔ j) ⟨c j, e3 j⟩
  choose b' hb' hab' using this
  refine ⟨∑ j, b' j • b j, Submodule.sum_mem _ (fun j _ => invariant_smul_mem_invariants' W T (b' j) (hb' j) (b j) (hb j)),
    ?_⟩
  rw [hxa, Finset.smul_sum]
  exact Finset.sum_congr rfl (fun j _ => by rw [hab' j, mul_smul])
end Formalism.MainNotions.LiftingTheory
