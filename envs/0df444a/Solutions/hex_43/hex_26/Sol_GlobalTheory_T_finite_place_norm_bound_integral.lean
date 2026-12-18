-- Prove2me | solution 1 for GlobalTheory.T.finite_place_norm_bound_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T01:22:35.258563+00:00
-- url     : https://prove2.me/submissions/30a95a16-8f9b-42e0-a580-84bf19521496

import Mathlib
import Definitions.hex_b9.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePlaceNormBoundIntegral
import Mathlib
import Definitions.hex_51.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DrAtNonneg
import Definitions.hex_bf.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePlaceNormBoundIntegralStatement
import Theorems.hex_4f.hex_39.Thm_GlobalTheory_CovHt_Link_drAt_le_of_finN_le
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
open AlgebraicGeometry CategoryTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Hypotheses2 → HypothesesH → ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (Φ : s.Flag) (k : s.Comp) (la : AllWt.Weight S.Dw) (f : (Φ.C k).Y.Fn), f ∈ (Φ.C k).Y.H0 ((Φ.C k).Lw la) → ∀ (p : ℕ) [Fact p.Prime] (a : ℝ), (∀ v : HeightOneSpectrum (𝓞 D.what₂.LL), (p : 𝓞 D.what₂.LL) ∈ v.asIdeal → ∀ e y, finN Φ k la v e y f ≤ NumberField.HeightOneSpectrum.adicAbv D.what₂.LL v (p : D.what₂.LL) ^ a) → ∀ (ι : AlgebraicClosure D.what₂.LL →+* ℂ_[p]) (y : AlgPt (Φ.C k).Y), drAt Φ k la p (spMap ι ≫ y.1) f ≤ (p : ℝ) ^ (-a) := by
  first | exact @GlobalTheory.CovHt.Link.drAt_le_of_finN_le | exact GlobalTheory.CovHt.Link.drAt_le_of_finN_le | (intros; apply GlobalTheory.CovHt.Link.drAt_le_of_finN_le <;> assumption)
end _root_.GlobalTheory.T
