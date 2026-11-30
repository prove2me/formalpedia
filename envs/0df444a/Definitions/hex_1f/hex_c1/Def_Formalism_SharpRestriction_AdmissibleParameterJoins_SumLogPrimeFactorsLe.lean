-- Prove2me | Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
-- name    : Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T11:59:05.659352+00:00
-- url     : https://prove2.me/theorems/1fc18736-b425-57bc-8783-b4da539c0f5b
-- title:
--   Sum Log Prime Factors Le
-- statement:
--   Definitions and structural lemmas for Sum Log Prime Factors Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SumLogPrimeFactorsLe.lean

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_d0.hex_be.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_DualPl
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Pointwise
noncomputable section
namespace Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.HN
section Scale
variable {K V ι : Type} [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K]
  [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] [Fintype ι] [DecidableEq ι]
end Scale
section places
variable {K : Type} [Field K] [NumberField K]
end places
variable {D : D7} (L : SizeData₂ D)
def MuZero {eps : ℝ} (Fm : FamP eps) : Prop :=
  ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, (Fm.L x i).ZeroAbove
def MuFG {eps : ℝ} (Fm : FamP eps) : Prop :=
  ∃ x0 : ℝ, ∀ x ≥ x0, ∀ (i : Fm.Ix x) u, ((Fm.D x i).div.Nu u).L.FG
def MuRank {eps : ℝ} (Fm : FamP eps) : Prop :=
  ∃ x0 : ℝ, ∀ x ≥ x0, ∀ (i : Fm.Ix x) u, 0 < ((Fm.D x i).div.Nu u).rank
def MuTu {eps : ℝ} (Fm : FamP eps) : Prop :=
  ∃ C x0 : ℝ, ∀ x ≥ x0, ∀ (i : Fm.Ix x) u,
    Real.log (((Fm.D x i).mem u).A.T : ℝ) ≤ C * (Fm.L x i).sc.X'' (Fm.D x i).R.n
def MuDGam {eps : ℝ} (Fm : FamP eps) : Prop :=
  ∃ C x0 : ℝ, ∀ x ≥ x0, ∀ (i : Fm.Ix x) u,
    Real.log (((Fm.D x i).mem u).C.DGam : ℝ) ≤ C * (Fm.L x i).sc.X'' (Fm.D x i).R.n
end Formalism.MainNotions.J
end


