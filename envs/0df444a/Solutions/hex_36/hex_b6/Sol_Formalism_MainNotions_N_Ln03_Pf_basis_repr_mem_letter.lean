-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln03.Pf.basis_repr_mem_letter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:12:04.144131+00:00
-- url     : https://prove2.me/submissions/3f14b247-9342-4011-8ef4-10a960094f9c

import Definitions.hex_e9.hex_9c.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_IdempotentMemInvariants
import Definitions.hex_4d.hex_a1.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_ExistsBasisOfSurjective
import Definitions.hex_ec.hex_8f.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_BasisCombinationMemInvariants
import Theorems.hex_b5.hex_49.Thm_Formalism_MainNotions_N_Ln03_Pf_basis_repr_gamma
import Theorems.hex_fe.hex_78.Thm_Formalism_MainNotions_N_Ln03_Pf_basis_repr_idempotent_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G Formalism.MainNotions.N.Ln03
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL : Type} [Field LL] [Algebra Qp LL]
    {O : Type} [CommRing O] [Algebra O LL] [TopologicalSpace LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
    [Fintype (K →ₐ[Qp] LL)]
variable {T : LocLat G Qp LL O} {r : ℕ}
variable (B : Module.Basis (Fin r) W.EE (W.DD T)) (hB : ∀ j, ∀ δ ∈ W.DelF, W.γD T δ (B j) = B j)
include hB
namespace Formalism.MainNotions.N.Ln03.Pf
theorem _root_.solution (i : ZMod n) (x : W.DD T) (hx : x ∈ DDl W T i) (j : Fin r) :
    B.repr x j ∈ EEl W i := by
  refine ⟨?_, fun δ hδ => ?_⟩
  · rw [← basis_repr_idempotent_smul, hx.1]
  · rw [← basis_repr_gamma B hB x δ hδ, hx.2 δ hδ]
end Formalism.MainNotions.N.Ln03.Pf
