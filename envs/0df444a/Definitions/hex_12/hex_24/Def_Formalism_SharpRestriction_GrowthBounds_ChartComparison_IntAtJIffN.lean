-- Prove2me | Definitions.hex_12.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_IntAtJIffN
-- name    : Formalism_SharpRestriction_GrowthBounds_ChartComparison_IntAtJIffN
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T01:06:23.223223+00:00
-- url     : https://prove2.me/theorems/12246b72-93d2-5e86-97e5-f43f3e110226
-- title:
--   Int At JIff N
-- statement:
--   Definitions and structural lemmas for Int At JIff N, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartComparison/IntAtJIffN.lean

import Definitions.hex_d1.hex_bf.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_StepIn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.G.CmpJ
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Gen
variable {Tau : Type} [Fintype Tau] {n : ℕ}
end Gen
variable {D : D7} {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  {M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P} {p : ℕ}
  {i : ℕ} {hi : i ≤ D.R.m} {G : GAtP p} (S : StepIn M i hi G)
namespace StepIn
def sTw (β : S.Ch) (cl : {c // S.chOf c = β}) (B' : GL (Fin (D.R.N i)) D.host.E) : ℂ :=
  S.kTw β * ((S.tw β).ch ((S.K β).y cl) : ℂ) *
    ∏ τ, (atInf (embT D) (B'⁻¹ : GL (Fin (D.R.N i)) D.host.E).1 τ).det ^ (-(cTw D i))
def TwUnit (w : D.what₂.places.Pl) (β : S.Ch) : Prop :=
  ∀ (cl : {c // S.chOf c = β}) (B' : GL (Fin (D.R.N i)) D.host.E),
    IsLocBasis (D.what₂.places.resChar w) (dualSet (sigD D : D.host.E →+* D.host.E) (gramN D i hi) (S.lat cl.1)) B' →
    ∃ r : D.what₂.LL, r ∈ Formalism.BasicNotions.intW D.what₂.places w ∧ r⁻¹ ∈ Formalism.BasicNotions.intW D.what₂.places w ∧ D.what₂.embLL r = S.sTw β cl B'
def IntAtN (w : D.what₂.places.Pl) (β : S.Ch) (x : (M.lat i).V) (cl : {c // S.chOf c = β}) : Prop :=
  ∀ B' : GL (Fin (D.R.N i)) D.host.E,
    IsLocBasis (D.what₂.places.resChar w) (dualSet (sigD D : D.host.E →+* D.host.E) (gramN D i hi) (S.lat cl.1)) B' →
    ∃ Pp ∈ IntSpan D w (M.lam i), ∀ z : Fr D i hi, S.embN β x cl z =
      fnOf _ (shiftOf (M.lam i)) (atInf (embT D) (B'⁻¹ : GL (Fin (D.R.N i)) D.host.E).1) Pp z
variable {S}
variable (S)
def ValIntN (e : D.what₂.LL →+* G.Kf) (w : D.what₂.places.Pl) : Prop :=
  ∀ β, ValIntAt (S.K β).lev (embT D) D.what₂.embLL (S.charts.gat β) e (S.loc β) S.pos (S.embN β) (S.K β).y (S.IntAtN w β)
variable {S}
end StepIn
end Formalism.MainNotions.G.CmpJ
end


