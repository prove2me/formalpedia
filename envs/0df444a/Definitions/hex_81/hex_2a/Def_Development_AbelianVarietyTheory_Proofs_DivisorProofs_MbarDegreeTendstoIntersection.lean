-- Prove2me | Definitions.hex_81.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MbarDegreeTendstoIntersection
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MbarDegreeTendstoIntersection
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:15:09.366073+00:00
-- url     : https://prove2.me/theorems/812a2c58-064a-5ddc-9852-51e41557e1ea
-- title:
--   Mbar Degree Tendsto Intersection
-- statement:
--   Definitions and structural lemmas for Mbar Degree Tendsto Intersection, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MbarDegreeTendstoIntersection.lean

import Mathlib
import Definitions.hex_76.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeVolSlopeOfTendsto
import Definitions.hex_cd.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagRootDivisorRelation
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open scoped ENNReal TensorProduct
namespace GlobalTheory.CovHt.Link.DegreePolynomialContinuity
variable {F : Type} [Field F] [NumberField F] {Y : Var F} {C : CxSt F}
variable (Y) in

noncomputable def degPoly (L b : Y.Dv) (x : ℝ) : ℝ :=
  ∑ S : Finset (Fin Y.dim), (∏ i, if i ∈ S then (1 : ℝ) else x) * (Y.inter (S.piecewise (fun _ => L) (fun _ => b)) : ℝ)
end GlobalTheory.CovHt.Link.DegreePolynomialContinuity
namespace GlobalTheory.CovHt.Link.DegreePolynomialContinuity
variable {D : D7} {A : Amb D} {N j : ℕ} (S : Sig A N j)
variable {κ : Lv A} {s : FinalTheorems S κ} (Φ : s.Flag) (k : s.Comp)
end GlobalTheory.CovHt.Link.DegreePolynomialContinuity
namespace GlobalTheory.CovHt.Link
end GlobalTheory.CovHt.Link


