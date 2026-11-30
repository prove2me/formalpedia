-- Prove2me | Definitions.hex_05.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoeffApplyDPIvOfKvalGe
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoeffApplyDPIvOfKvalGe
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T11:42:10.747026+00:00
-- url     : https://prove2.me/theorems/05308767-1431-52c6-bc1f-24cb2bc9d861
-- title:
--   Coeff Apply DPIv Of Kval Ge
-- statement:
--   Definitions and structural lemmas for Coeff Apply DPIv Of Kval Ge, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CoeffApplyDPIvOfKvalGe.lean

import Mathlib
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_9a.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsPlaceCofactorValuationLowerBound
import Definitions.hex_4f.hex_41.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ModelsOK
import Definitions.hex_47.hex_83.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Cobdry
import Definitions.hex_25.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualOm
import Theorems.hex_f8.hex_48.Thm_Formalism_L2_G_Pend_norm_k0ToC_le_iff
import Theorems.hex_a2.hex_30.Thm_Formalism_L2_G_Pend_norm_wToC_unit
import Theorems.hex_75.hex_e6.Thm_Formalism_L2_G_Pend_witt_fraction_to_Cp_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.FrobeniusOrbits GlobalTheory.TwU Classical
noncomputable section
namespace GlobalTheory.KvalAgree
section Val
variable {p : ℕ} [Fact p.Prime]
open Formalism.L2.G.Pend (k0ToC wToC witt_fraction_to_Cp_algebraMap norm_k0ToC_le_iff norm_p_C norm_wToC_unit)
end Val
section Mat
end Mat
section Lin
open Formalism.L2.G.Pend (k0ToC)
variable {Lt : Type} [Fintype Lt] [DecidableEq Lt] {N0 N1 : ℕ} {p : ℕ} [Fact p.Prime]
def psi {σ τ : Type} (zi : Lt × Fin N0 × Fin N1 → σ) (fi : Lt × ℕ × Fin N0 → τ) :
    MvPolynomial (product_zeroth_first_parts.XZ Lt N0 N1) ℤ →+* MvPolynomial σ (MvPolynomial τ ℤ) :=
  MvPolynomial.eval₂Hom (Int.castRingHom _)
    (Sum.elim (fun x => MvPolynomial.C (MvPolynomial.X (fi x))) (fun y => MvPolynomial.X (zi y)))
end Lin
section Main
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (j : ℕ) (v : X.Pl)
def colDet (s : Fin (X.G.P.n' v)) (h : ℕ) (J : ℕ → Fin (NN X.G.P.m X.t (j + 1))) :
    MvPolynomial (X.ZA j) (MvPolynomial (X.FrI j) ℤ) :=
  Matrix.det (Matrix.of fun (i i' : Fin h) =>
    ∑ a : Fin (NN X.G.P.m X.t j),
      MvPolynomial.C (MvPolynomial.X (⟨v, (s, i.val, a)⟩ : X.FrI j)) *
        MvPolynomial.X (⟨v, (s, a, J i'.val)⟩ : X.ZA j))
variable [NeZero (X.G.P.n' v)]
def zi : ZMod (X.G.P.n' v) × Fin (NN X.G.P.m X.t j) × Fin (NN X.G.P.m X.t (j + 1)) → X.ZA j :=
  fun y => ⟨v, (toFin y.1, y.2)⟩
def fi : ZMod (X.G.P.n' v) × ℕ × Fin (NN X.G.P.m X.t j) → X.FrI j :=
  fun x => ⟨v, (toFin x.1, x.2)⟩
end Main
end GlobalTheory.KvalAgree
end


