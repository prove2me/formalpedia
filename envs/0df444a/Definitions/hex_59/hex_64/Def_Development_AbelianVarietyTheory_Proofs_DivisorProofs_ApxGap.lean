-- Prove2me | Definitions.hex_59.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApxGap
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApxGap
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:19:43.048102+00:00
-- url     : https://prove2.me/theorems/5964d5b1-100f-5ce3-ac7a-69ad7eacac89
-- title:
--   Apx Gap
-- statement:
--   Definitions and structural lemmas for Apx Gap, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ApxGap.lean

import Mathlib
import Definitions.hex_76.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeVolSlopeOfTendsto
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CovHt.Link
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {s : FinalTheorems S κ}
def apxGap (Φ : s.Flag) (L : CmList A) (x : ToroidalCompactificationData s) (P : Mean4O.PolOf x Φ) (B : ℝ) (u : AllWt.Weight S.Dw) (r : ℚ)
    (k : s.Comp) (σ : D.what₂.LL →+* ℂ) (y : Pts (Φ.C k).Y σ) : ℝ :=
  lnN (GlobalTheory.ShFam.DeKeyTrue.hodgeLw x Φ k σ u) (genAt ((Φ.C k).Lw u) (under y)) y -
    lnN ((mbarOf P B (wtR L u) r k).m σ) (genAt ((Φ.C k).Lw u) (under y) ^ ((mbarOf P B (wtR L u) r k).n : ℕ)) y /
      (((mbarOf P B (wtR L u) r k).n : ℕ) : ℝ)
end GlobalTheory.CovHt.Link


