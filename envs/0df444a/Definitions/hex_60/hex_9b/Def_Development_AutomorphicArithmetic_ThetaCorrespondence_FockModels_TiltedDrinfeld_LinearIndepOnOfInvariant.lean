-- Prove2me | Definitions.hex_60.hex_9b.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_TiltedDrinfeld_LinearIndepOnOfInvariant
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_TiltedDrinfeld_LinearIndepOnOfInvariant
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T06:39:20.957483+00:00
-- url     : https://prove2.me/theorems/609bd501-4d03-54b9-8856-493ebd879093
-- title:
--   Linear Indep On Of Invariant
-- statement:
--   Definitions and structural lemmas for Linear Indep On Of Invariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/FockModels/TiltedDrinfeld/LinearIndepOnOfInvariant.lean

import Mathlib
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_76.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FinrankDpstUnramifiedLeDimRepresentation
import Definitions.hex_b5.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KummerNotFrac
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module GlobalTheory.Pst
namespace UpperTheory.Lit.Drps
variable {l : ℕ} [Fact l.Prime]
section Coord
variable {S : Type} [CommRing S] [Algebra ℚ_[l] S] {V : Type} [AddCommGroup V] [Module ℚ_[l] V]
  {d : ℕ} (b : Basis (Fin d) ℚ_[l] V)
def cS (i : Fin d) : V ⊗[ℚ_[l]] S →ₗ[ℚ_[l]] S :=
  (TensorProduct.lid ℚ_[l] S).toLinearMap ∘ₗ (b.coord i).rTensor S
end Coord
section Periods
variable {G : Type} [Group G] {K₀ K : Type} [Field K₀] [Field K]
    [Algebra ℚ_[l] K₀] [Algebra ℚ_[l] K] [Algebra K₀ K] [IsScalarTower ℚ_[l] K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra ℚ_[l] B] [Algebra K₀ B] [IsScalarTower ℚ_[l] K₀ B]
    [Algebra ℚ_[l] BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower ℚ_[l] K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower ℚ_[l] K₀ BdR]
    (PD : PeriodData G ℚ_[l] K₀ K B BdR)
    {V : Type} [AddCommGroup V] [Module ℚ_[l] V] [FiniteDimensional ℚ_[l] V]
    {d : ℕ} (b : Basis (Fin d) ℚ_[l] V) (ρ : Representation ℚ_[l] G V)
end Periods
section Pst
variable {P : LocPrime l} {AI : LocAinf l P} {K : FinExt l}
  {V : Type} [AddCommGroup V] [Module ℚ_[l] V] [FiniteDimensional ℚ_[l] V]
  (ρ : Representation ℚ_[l] ↥(GK K) V)
end Pst
end UpperTheory.Lit.Drps


