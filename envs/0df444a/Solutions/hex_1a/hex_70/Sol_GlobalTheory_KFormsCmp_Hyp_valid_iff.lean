-- Prove2me | solution 1 for GlobalTheory.KFormsCmp.Hyp.valid_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:52:51.859346+00:00
-- url     : https://prove2.me/submissions/d5c8ac24-6d70-4ee3-93af-740429679675

import Mathlib
import Definitions.hex_69.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_WeightedChainData
import Definitions.hex_a8.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_AmbientLatticeAvoidance
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_49.hex_75.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DecorationLiftStdLatticeReductionStatement
import Definitions.hex_8d.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralGlReductionModPrimeStatement
import Definitions.hex_43.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDecorationExtensionAtPrimesStatement
import Definitions.hex_a4.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemParahoricOfTrivialReductionStatement
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharMulInvEqOneStatement
import Definitions.hex_7f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOneStatement
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaQuotientCharMulInvEqOneStatement
import Definitions.hex_76.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralDivUniformizerOfRedZeroStatement
import Definitions.hex_50.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDivLatticeQuotient
import Definitions.hex_2e.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaSupportInDivLattice
import Definitions.hex_34.hex_db.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumSupportDivLatticeInterior
import Definitions.hex_aa.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumPeriodicMulLatticeInterior
import Definitions.hex_cd.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumSupportDivLatticeFinal
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumPeriodicMulLatticeFinal
import Definitions.hex_80.hex_51.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StabCardOfStabTie
import Theorems.hex_9a.hex_e1.Thm_GlobalTheory_KFormsCmp_Hyp_psi_eq
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_b1.hex_2e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WeightedChainData_cpy_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.WeightedChainData
noncomputable section
open GlobalTheory GlobalTheory.KFormsCmp
variable {D : D7} {u : D.what₂.Word} {μ : D.what₂.Tup} {T : ChainData D u μ}
  {abelian₂ : HeightOneSpectrum (𝓞 T.X.E) → Submodule (𝓞 T.X.E) (Sp T.X.E (AmbientLatticeAvoidance.rkTop D.R))}
  {dep : HeightOneSpectrum (𝓞 T.X.E) → ℕ}
namespace GlobalTheory.KFormsCmp
namespace Hyp
theorem _root_.solution (H : Hyp T) {i : ℕ} (hi : i ≤ D.R.m) {a : APt T i} {p : T.Lab i} (h : Over T i a p) :
    AmbientLatticeAvoidance.Pt.Valid T.Ch T.sel T.xi T.cst T.L a ↔ T.Admissible i p := by
  have hm := D.R.two_le_m
  have key : i + 1 = D.R.m → (AmbientLatticeAvoidance.YbOk T.Ch T.sel T.xi T.cst T.L a.1 a.2.2 ↔
      p.2.2 ∈ ybSet T.sel T.xi T.cst p.2.1.deco.1.N ∧
      ∀ P : T.SB, ∃ (al : T.L.β (D.R.m - 2)) (x₀ : HomE T.X.E (D.R.N (D.R.m - 2)) (D.R.N (D.R.m - 2 + 1))),
        PsiAt T.Ch T.sel T.xi T.cst (D.R.m - 2) P (T.L.h (D.R.m - 2) al P) x₀
          (cpy T.X.E _ _ ((p.2.1.fr P).symm (repY p.2.2))) ≠ 0) := fun h1 => by
    have h2 := h.cos h1
    obtain rfl : i = D.R.m - 2 + 1 := by omega
    unfold AmbientLatticeAvoidance.YbOk
    rw [h2, h.lat]
    refine and_congr_right fun hY => forall_congr' fun P => exists_congr fun al => exists_congr fun x₀ => ?_
    rw [cpy_self, ← H.psi_eq h hY P al x₀, show ∀ y, AmbientLatticeAvoidance.reix T.X.E _ _ y = cpy T.X.E _ _ y from fun _ => rfl, cpy_self]
  unfold AmbientLatticeAvoidance.Pt.Valid ChainData.Admissible
  rw [h.idx, Option.isSome_iff_ne_none]
  constructor
  · rintro ⟨h1, h2, h3, -⟩
    exact ⟨h1, fun e => h2 e.ge, fun e => (h.cos' e).2, fun e => (key e).1 (h3 e)⟩
  · rintro ⟨h1, h2, -, h4⟩
    exact ⟨h1, fun e => h2 (le_antisymm hi e), fun e => (key e).2 (h4 e), fun e => (h.cos' e).1⟩
end Hyp
end GlobalTheory.KFormsCmp
