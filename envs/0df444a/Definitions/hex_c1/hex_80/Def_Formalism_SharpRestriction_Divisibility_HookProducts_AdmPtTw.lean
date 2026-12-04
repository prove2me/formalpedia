-- Prove2me | Definitions.hex_c1.hex_80.Def_Formalism_SharpRestriction_Divisibility_HookProducts_AdmPtTw
-- name    : Formalism_SharpRestriction_Divisibility_HookProducts_AdmPtTw
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T18:08:39.254442+00:00
-- url     : https://prove2.me/theorems/c18044c4-7d22-5512-a5ab-d3acd10dcaeb
-- title:
--   Adm Pt Tw
-- statement:
--   Definitions and structural lemmas for Adm Pt Tw, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/AdmPtTw.lean

import Mathlib
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Definitions.hex_82.hex_14.Def_Formalism_LocalToGlobal_HilbertRowConditions_RowPin
import Theorems.hex_ba.hex_f1.Thm_Formalism_BasicNotions_DGamMink_chTw
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Ker NumberField
namespace Formalism.MainNotions.DIV.HookProducts.AdmPtTw
def PtT (D : D7) (u : D.what₂.Word) (μ : D.what₂.Tup) :
    ((D.chTw u μ).cls D.R.m → (D.chTw u μ).Y D.R.m → ℂ) →ₗ[ℂ] (D.PTw u μ).Wrow :=
  (D.PTw u μ).lowerMap ∘ₗ (D.PTw u μ).evz
structure PendTw (D : D7) (T : TwForms D) (u : D.what₂.Word) (μ : D.what₂.Tup) where
  br : D.what₂.Tau → (MvPolynomial (Fin (D.R.N D.R.m) × Fin (D.R.N D.R.m)) ℂ →ₗ[ℂ]
    MvPolynomial (Fin (D.R.N D.R.m - 1) × Fin (D.R.N D.R.m - 1)) ℂ)
  coM : D.what₂.places.Pl → (T.fm u μ).clsP → (((D.chTw u μ).Y D.R.m → ℂ) →ₗ[ℂ]
    MvPolynomial (D.what₂.Tau × Fin (D.R.N D.R.m) × Fin (D.R.N D.R.m)) ℂ)
  coP : D.what₂.places.Pl → ((D.PTw u μ).Wrow →ₗ[ℂ] ((T.fm u μ).clsP →
    MvPolynomial (D.what₂.Tau × Fin (D.R.N D.R.m - 1) × Fin (D.R.N D.R.m - 1)) ℂ))
  Pt_eq : ∀ w, ∀ φ ∈ (T.fm u μ).Fi D.R.m, ∀ c,
    coP w (PtT D u μ φ) c = blk (fun τ => br τ) (coM w c (φ ((T.fm u μ).til c)))
  lat_co : ∀ w, ∀ x ∈ (T.fm u μ).S D.R.m w, ∀ c,
    coM w c ((T.fm u μ).emb D.R.m x ((T.fm u μ).til c)) ∈ IntSpan D w ((D.fm u).lam D.R.m)
  pt_co : ∀ w, ∀ z ∈ (T.fm u μ).ptC,
    (∃ y ∈ (T.fm u μ).SP w, (T.fm u μ).ptEmb y = z) ↔ ∀ c, coP w z c ∈ IntSpan D w (D.fm u).sg
def LowerTieTwAt (D : D7) (T : TwForms D) (u : D.what₂.Word) (μ : D.what₂.Tup) : Prop :=
  (∀ φ ∈ (T.fm u μ).Fi D.R.m, PtT D u μ φ ∈ (T.fm u μ).ptC) ∧ (D.fm u).SgInterlace ∧
    ∃ P : PendTw D T u μ, ∀ τ, P.br τ = brOne ℂ (Nm_succ D.R).symm (lamTr D u τ) (sgTr D u τ)
variable {D : D7} {T : TwForms D} {u : D.what₂.Word} {μ : D.what₂.Tup}
end Formalism.MainNotions.DIV.HookProducts.AdmPtTw


