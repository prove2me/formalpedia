-- Prove2me | Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
-- name    : Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T11:07:04.180754+00:00
-- url     : https://prove2.me/theorems/b04cd28d-e7ac-42ed-a672-e653010edc15
-- title:
--   Depth Tie
-- statement:
--   Definitions and structural lemmas for Depth Tie, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/DepthTie.lean

import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_94.hex_f6.Def_Formalism_LocalToGlobal_ProjectiveLattices_HalfOneAddSqrtNegIsIntegral
import Definitions.hex_7c.hex_83.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthPins
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions
section Gen
variable {R : Type} [CommRing R] [IsDedekindDomain R]
end Gen
section Comparison₂
variable {D : D7}
def toOK (x : 𝓞 D.host.E) (hx : (x : D.host.E) ∈ D.host.K) : 𝓞 D.host.K :=
  ⟨⟨(x : D.host.E), hx⟩, (isIntegral_algHom_iff (IntermediateField.val D.host.K).toRingHom.toIntAlgHom
    Subtype.val_injective).1 x.isIntegral_coe⟩
abbrev halfI (T : Core D) (i : Fin 2) : Ideal (𝓞 D.host.E) :=
  (T.pb i).asIdeal.map (algebraMap (𝓞 D.host.K) (𝓞 D.host.E))
open Classical in

def piOf (T : Core D) (EX : ErrX D) (i : Fin 2) : 𝓞 D.host.E :=
  if barE D (EX.piG i) ∈ halfI T i then barE D (EX.piG i) else EX.piG i
def depPageOf (D : D7) (Tn : ℕ+) (vd : ℕ → ℝ) : DepPage where
  T := Tn
  g1 := D.host.g 0
  g2 := D.host.g 1
  q1 := D.host.q
  dd := D.host.d
  sm := D.host.small
  f := D.R.f
  r := D.R.r
  vd := vd
def depDataOf (T : Core D) (EX : ErrX D) (Tn : ℕ+) (vd : ℕ → ℝ) (aL aF : ℕ → (D.host.E →+* ℂ) × ℕ → ℕ)
    (nW Dp Dm : ℕ → ℕ) : DepData D.host.E where
  Q := depPageOf D Tn vd
  aL := aL
  aF := aF
  nW := nW
  Dp := Dp
  Dm := Dm
  pi := piOf T EX
variable (T : Core D) (EX : ErrX D) (Tn : ℕ+) (vd : ℕ → ℝ) (aL aF : ℕ → (D.host.E →+* ℂ) × ℕ → ℕ) (nW Dp Dm : ℕ → ℕ)
def HalfEX (T : Core D) (EX : ErrX D) : Prop := ∀ i, barE D (EX.piG i) ∈ halfI T i
end Comparison₂
end Formalism.L2.Pj


