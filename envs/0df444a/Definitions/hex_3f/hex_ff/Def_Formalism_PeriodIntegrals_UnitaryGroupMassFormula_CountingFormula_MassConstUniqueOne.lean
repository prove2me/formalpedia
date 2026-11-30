-- Prove2me | Definitions.hex_3f.hex_ff.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_MassConstUniqueOne
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_MassConstUniqueOne
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T09:26:35.74405+00:00
-- url     : https://prove2.me/theorems/3fff304e-7eaf-4337-85be-e676c05217f6
-- title:
--   Mass Const Unique One
-- statement:
--   Definitions and structural lemmas for Mass Const Unique One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/MassConstUniqueOne.lean

import Mathlib
import Definitions.hex_bb.hex_45.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_StepsR
import Definitions.hex_b8.hex_6c.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_SiegelMassRatioOfLI
import Theorems.hex_e7.hex_77.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_mem
import Theorems.hex_37.hex_ff.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal Formalism.L2.SG.Pf.Cnt
open Classical
noncomputable section
namespace PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
open Formalism.HermitianLattices.Ext.L3
section Local
variable (K F : Type) [Field K] [Field F] [NumberField F] [Algebra F K]
def vT (T : ℕ) (𝔭 : Ideal (𝓞 F)) : ℕ :=
  Multiset.count 𝔭 (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {((T : ℕ) : 𝓞 F)}))
def glueT (T : ℕ) : ℝ :=
  ∏' 𝔭 : {𝔭 : Ideal (𝓞 F) // 𝔭.IsMaximal},
    (if ((T : ℕ) : 𝓞 F) ∈ 𝔭.1 then
      (Ideal.absNorm 𝔭.1 : ℝ) ^ vT F T 𝔭.1 * (1 - etaF K F 𝔭.1 * (Ideal.absNorm 𝔭.1 : ℝ)⁻¹) else 1)
def lamT (k T : ℕ) : ℝ :=
  ∏' 𝔭 : {𝔭 : Ideal (𝓞 F) // 𝔭.IsMaximal},
    (if ((T : ℕ) : 𝓞 F) ∈ 𝔭.1 then
      (Ideal.absNorm 𝔭.1 : ℝ) ^ ((k - 1) * vT F T 𝔭.1) *
        (1 - etaF K F 𝔭.1 ^ k * (Ideal.absNorm 𝔭.1 : ℝ) ^ (-(k : ℤ))) /
        (1 - etaF K F 𝔭.1 * (Ideal.absNorm 𝔭.1 : ℝ)⁻¹) else 1)
end Local
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def RowsGenus : Prop :=
  ∀ (D : Formalism.BasicNotions.D7) (u u' : D.what₂.Word),
    (D.mem u).A.T ≡ (D.mem u').A.T [MOD (Lat.gS D) ^ 2] →
    ∀ (F0 : FlagG (VS D) D.R.rS (Tn u)) (what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)),
      IsRowReps D F0 what₂ →
        ∃ (V0 : Type) (_ : AddCommGroup V0) (_ : Module D.host.E V0) (_ : FiniteDimensional D.host.E V0)
          (_ : Module (𝓞 D.host.E) V0) (_ : IsScalarTower (𝓞 D.host.E) D.host.E V0)
          (h0 : V0 →ₗ⋆[D.host.E] V0 →ₗ[D.host.E] D.host.E) (L0 : Submodule (𝓞 D.host.E) V0),
          h0.IsSymm ∧ IsTotPosDef h0 ∧ finrank D.host.E V0 = D.R.k ∧ Submodule.IsLattice D.host.E L0 ∧
          Formalism.HermitianLatticesTheory.IsIntegralLat h0 L0 ∧
          Formalism.MainNotions.S.Cnt.massRows D F0 what₂ = Formalism.HermitianLatticesTheory.mass h0 L0 * glueT D.host.E D.host.F (D.mem u).A.T ∧
          lamG D.host.F h0 L0 = lamT D.host.E D.host.F D.R.k (D.mem u).A.T
def LamGlue : Prop :=
  ∀ (K F : Type) [Field K] [Field F] [NumberField F] [Algebra F K] (k T : ℕ), 1 ≤ k → 0 < T →
    lamT K F k T * glueT K F T = (T : ℝ) ^ (k * finrank ℚ F) *
      ∏' 𝔭 : {𝔭 : Ideal (𝓞 F) // 𝔭.IsMaximal},
        (if ((T : ℕ) : 𝓞 F) ∈ 𝔭.1 then
          1 - etaF K F 𝔭.1 ^ k * (Ideal.absNorm 𝔭.1 : ℝ) ^ (-(k : ℤ)) else 1)
section Const
variable {K F : Type} [Field K] [NumberField K] [StarRing K] [Field F] [NumberField F] [Algebra F K]
end Const
end PI.UnitaryGroupMassFormula.CntFormula.RowsMassW


