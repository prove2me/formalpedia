-- Prove2me | Definitions.hex_29.hex_ec.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsTrm
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsTrm
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T08:45:54.578473+00:00
-- url     : https://prove2.me/theorems/29ece287-9ca7-453f-99d5-54464963755e
-- title:
--   Rows Trm
-- statement:
--   Definitions and structural lemmas for Rows Trm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean

import Definitions.hex_8f.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDef
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Uni
variable {K : Type*} [CommRing K] {N : ℕ}
def rows_tw {r : ℕ} (B : Matrix (Fin (r + 1)) (Fin (r + 1)) K) : Matrix (Fin (r + 1)) (Fin (r + 1)) K :=
  Matrix.of fun i j => (-1) ^ (r - i.val) * B i j * (-1) ^ (r - j.val)
end Uni
section Inv
variable {D : D7}
end Inv
section Size
variable {D : D7}
end Size
section Term
variable {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
end Term
section Term2
variable {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
def rows_Kt (t : D.s.Term u u') : ℝ :=
  ∏ τ, chRatio (Tr D u) (Tr D u') (Y.W τ).z (Y.W τ).z' (Y.γ t τ)
def rows_Mt (C δ : ℝ) (t : D.s.Term u u') : ℝ :=
  ∏ τ, ampMinF D C δ τ u u' (Y.W τ).z (Y.W τ).z' (Y.γ t τ)
end Term2
section Dict
open NumberField
def rows_embSum (D : D7) : D.what₂.Tau ⊕ D.what₂.Tau → (D.host.E →+* ℂ)
  | Sum.inl τ => embS D τ
  | Sum.inr τ => ComplexEmbedding.conjugate (embS D τ)
variable {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
end Dict
section Pos
variable {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
include Y
end Pos
section Small
open NumberField
variable {D : D7}
variable {large₂ : SizeData₂ D} {X : TermTie D} {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
include Y
end Small
section Small2
variable {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
end Small2
end Formalism.MainNotions.BridgeLemma₂
end


