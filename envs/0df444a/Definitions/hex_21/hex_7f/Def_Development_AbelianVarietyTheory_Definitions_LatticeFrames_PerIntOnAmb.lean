-- Prove2me | Definitions.hex_21.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PerIntOnAmb
-- name    : Development_AbelianVarietyTheory_Definitions_LatticeFrames_PerIntOnAmb
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T13:54:15.702705+00:00
-- url     : https://prove2.me/theorems/217f9bcc-58e9-5dc3-af1c-5f0da2e0c4a6
-- title:
--   Per Int On Amb
-- statement:
--   Definitions and structural lemmas for Per Int On Amb, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/PerIntOnAmb.lean

import Mathlib
import Definitions.hex_d3.hex_68.Def_Formalism_LocalRingCardinality_DataAmbForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Core.Int
open Formalism.BasicNotions NumberField IsDedekindDomain
variable (D : D7) (u : D.what₂.Word)
def ValGe (w : D.what₂.places.Pl) (z : ℂ) (s : ℝ) : Prop :=
  ∃ y : D.what₂.LL, D.what₂.embLL y = z ∧ (y = 0 ∨ s ≤ (vAdd (D.plEq w) y : ℝ))
def PerGeOn (N : Submodule (𝓞 D.what₂.LL) (D.div.Nu u).V) (w : D.what₂.places.Pl) (s : ℝ) : Prop :=
  ∀ φ ∈ N, ∀ F ∈ (D.what₂.Mtilde D.what₂.mu0).carrier,
    ValGe D w (D.what₂.perCol u D.what₂.mu0 (D.jN u φ) F) s
def vGam (w : D.what₂.places.Pl) : ℝ :=
  (padicValNat (D.what₂.places.resChar w) (D.mem u).C.DGam : ℝ)
def PeriodInt : Prop :=
  ∀ x ∈ (D.fm u).ptLat.L, ∀ F ∈ (D.what₂.Mtilde D.what₂.mu0).carrier,
    ∃ y : D.what₂.LL, D.what₂.embLL y = (D.mem u).P.period ((D.fm u).ptEmb x) ((D.eMt u).symm F) ∧
      ∀ w : D.what₂.places.Pl,
        y = 0 ∨ -((D.what₂.places.ramIdx w : ℝ) * vGam D u w) ≤ (vAdd (D.plEq w) y : ℝ)
def PtInt : Prop := ∃ h : (D.fm u).PRat, (D.fm u).PtilIntegral h
def PairInt (w : D.what₂.places.Pl) : Prop :=
  ∀ z ∈ locW D.what₂.places w ((D.fm u).lat D.R.m).L, ∀ F ∈ (D.what₂.Mtilde D.what₂.mu0).carrier,
    ValGe D w ((D.mem u).P.Ptil ((D.fm u).emb D.R.m z) ((D.eMt u).symm F))
      (-((D.what₂.places.ramIdx w : ℝ) * vGam D u w))
def ColGe (w : D.what₂.places.Pl) (x : ((D.fm u).lat 0).V) (s : ℝ) : Prop :=
  ∃ y : ((D.fm u).lat D.R.m).V, (D.fm u).emb D.R.m y = (D.mem u).C.col ((D.fm u).emb 0 x) ∧
    ∃ (a : D.what₂.LL) (z : ((D.fm u).lat D.R.m).V), z ∈ locW D.what₂.places w ((D.fm u).lat D.R.m).L ∧ y = a • z ∧
      (a = 0 ∨ (D.what₂.places.ramIdx w : ℝ) * s ≤ (vAdd (D.plEq w) a : ℝ))
def ColGeOn (N : Submodule (𝓞 D.what₂.LL) (D.div.Nu u).V) (w : D.what₂.places.Pl) (s : ℝ) : Prop :=
  ∀ φ ∈ N, ColGe D u w (D.nuIn u φ) s
def PerIntOn (N : Submodule (𝓞 D.what₂.LL) (D.div.Nu u).V) : Prop :=
  ∀ φ ∈ N, ∀ F ∈ (D.what₂.Mtilde D.what₂.mu0).carrier,
    ∃ y : 𝓞 D.what₂.LL, D.what₂.embLL (y : D.what₂.LL) = D.what₂.perCol u D.what₂.mu0 (D.jN u φ) F
def PerIntOnAmb (A : AmbForm D (RowSide.sharp D)) (N : Submodule (𝓞 D.what₂.LL) (D.div.Nu u).V) : Prop :=
  ∀ φ ∈ N, ∀ z ∈ (A.MtH D.what₂.mu0).L,
    ∃ y : 𝓞 D.what₂.LL, D.what₂.embLL (y : D.what₂.LL) = D.what₂.perCol u D.what₂.mu0 (D.jN u φ) (A.jAmb D.what₂.mu0 z)
def shift (S : Finset D.what₂.places.Pl) (n : D.what₂.places.Pl → ℤ) (N : Submodule (𝓞 D.what₂.LL) (D.div.Nu u).V) :
    Submodule (𝓞 D.what₂.LL) (D.div.Nu u).V :=
  Submodule.span (𝓞 D.what₂.LL)
    {x | ∃ a ∈ (∏ w ∈ S, ((D.plEq w).asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 D.what₂.LL)) D.what₂.LL) ^ (-(n w))),
      ∃ y ∈ N, x = (a : D.what₂.LL) • y}
end GlobalTheory.Core.Int


