-- Prove2me | Definitions.hex_a5.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsRowValNeZero
-- name    : Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsRowValNeZero
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:53:52.687479+00:00
-- url     : https://prove2.me/theorems/a534c6c0-b096-5eb2-87b0-0cdd3ccacb52
-- title:
--   Exists Row Val Ne Zero
-- statement:
--   Definitions and structural lemmas for Exists Row Val Ne Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/ExistsRowValNeZero.lean

import Mathlib
import Definitions.hex_3a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LowerTieTwAt
import Definitions.hex_fc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelsOverOfFamily
import Definitions.hex_40.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteDetermining
import Definitions.hex_70.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodTupleConditionOfIdempotentZero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_ad.hex_fe.Thm_GlobalTheory_LastSteps_Good_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.KerRat
namespace GlobalTheory.PerQ.Model
section Gen
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
  (P : LevFam X.E X.K R.r Pr.vGs)
end Gen
attribute [local instance] GlobalTheory.Mem.Col2.starE
variable {B : Base} {X : PreX B.toPre} (I : TC B X) (l : I.Laws)
def mtE (h : I.Ok) (u : B.Word) (a : I.ι) :
    MtP (Pr := B.primes X) B.wts I.Ch I.sel (I.tup a) I.Ps B.embLL ≃ₗ[ℂ] (I.per l u a).Mt :=
  mtEquiv (Pr := B.primes X) B.wts I.Ch I.sel (I.tup a) (I.cst a) (I.idx a) I.Ps u (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ => 0)
    (fun _ _ _ _ _ _ => 0) B.embLL (tilOk I h u a).2.2
open Classical in

def reRows {C : Cols B} (W : RowsRest B C) (M : ∀ μ, Rows.OLat B.O (B.embLL.comp B.OtoLL) (W.Amb μ))
    (e0 : ∀ u, (C.mem u).P.Mt ≃ₗ[ℂ] W.Amb C.mu0) (eT : ∀ u μ, (C.PTw u μ).Mt ≃ₗ[ℂ] W.Amb μ) : RowsRest B C :=
  { GaloisStage.adapt W with
    Mtilde := M
    eMt0 := e0
    eMtTw := eT
    perCol := fun u μ φ F =>
      if h : μ = C.mu0 then (C.mem u).P.PtilCol (W.eMu u φ).1 ((e0 u).symm (cast (congrArg W.Amb h) F))
      else (C.PTw u μ).PtilCol (C.e0Tw u μ (W.eMu u φ).1) ((eT u μ).symm F)
    perCol_base_eq_PtilCol := fun u φ F => by
      rw [dif_pos rfl]
      rfl
    perCol_tie := fun u μ h φ F => dif_neg h }
end GlobalTheory.PerQ.Model
end


