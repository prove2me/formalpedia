-- Prove2me | Definitions.hex_3a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LowerTieTwAt
-- name    : Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LowerTieTwAt
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T07:20:11.408158+00:00
-- url     : https://prove2.me/theorems/3ae735b8-bc3f-5496-b221-11fd3d1e5253
-- title:
--   Lower Tie Tw At
-- statement:
--   Definitions and structural lemmas for Lower Tie Tw At, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/LowerTieTwAt.lean

import Mathlib
import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Definitions.hex_fc.hex_69.Def_Formalism_SharpRestriction_Divisibility_StatementFT_PeriodPointConditions
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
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
namespace GlobalTheory.PerQ
section Coord
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Ker NumberField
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
end Coord
section Tw
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Forms
attribute [local instance] MemberForms.clsPFin
variable {D : D7} {cf : Formalism.L2.Host.CharFrame D} {nch : NChoice D} {tp : Formalism.L2.Host.TupTied D cf nch} {C : ColsTiedSym D}
  {Tw : TwForms D}
def resCTw (t : SymmetricTwistedColumnsAtPrimes tp C Tw) (u : D.what₂.Word) (μ : D.what₂.Tup) (hμ : μ ≠ D.what₂.mu0)
    (c : (Tw.fm u μ).clsP) (z : (D.PTw u μ).Wrow) : (D.PTw u μ).Wrow :=
  open Classical in
  (t.pt.val u μ hμ).eW.symm (fun c' => if c' = c then (t.pt.val u μ hμ).eW z c' else 0)
def pcLTw (t : SymmetricTwistedColumnsAtPrimes tp C Tw) (u : D.what₂.Word) (μ : D.what₂.Tup) (hμ : μ ≠ D.what₂.mu0)
    (c : (Tw.fm u μ).clsP) (z : (D.PTw u μ).Wrow) (G : (D.PTw u μ).Mt) : ℂ :=
  ((Nat.card ((Tw.fm u μ).stabilizer₂ c) : ℕ) : ℂ) *
    (Tw.fm u μ).ipP (resCTw t u μ hμ c (t.ptE.jM u μ G)) (resCTw t u μ hμ c z)
def PerDecTwT (Y : DivX D) (t : SymmetricTwistedColumnsAtPrimes tp C Tw) (u : D.what₂.Word) (μ : D.what₂.Tup) (hμ : μ ≠ D.what₂.mu0) : Prop :=
  ∀ x ∈ (Tw.fm u μ).ptLat.L, ∀ F ∈ (D.what₂.Mtilde μ).carrier, ∀ c,
    ∃ y : D.what₂.LL, D.what₂.embLL y = pcLTw t u μ hμ c ((Tw.fm u μ).ptEmb x) ((D.eMtTw u μ).symm F) ∧
      ∀ w : D.what₂.places.Pl, D.what₂.places.resChar w ∉ Y.Qp μ → y = 0 ∨ 0 ≤ vAdd (D.plEq w) y
end Tw
section Rows
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC
attribute [local instance] GlobalTheory.Mem.Col2.starE
variable {B : Base} {X : PreX B.toPre} (I : TC B X) (l : I.Laws)
def RowVal (u : B.Word) (a : I.ι) (G : (I.per l u a).Mt) : Prop :=
  ∀ c : (I.stX a).Cl, ∃ y ∈ nabAt B.fields.emb B.wts.sgTrue ((I.stX a).rep c).1.1.deco.1.N,
    (I.perIn u a).rd B.fields.emb B.embLL G c = MvPolynomial.map B.embLL y.1
structure RowInt (Z : TC.Later B (I.cols l)) : Prop where
  ref : ∀ u, ∀ F ∈ ((I.rec7 l Z).what₂.Mtilde (I.rec7 l Z).what₂.mu0).carrier, RowVal I l u I.mu0 (((I.rec7 l Z).eMt u).symm F)
  tw : ∀ u (a : (I.rec7 l Z).what₂.Tup), ∀ F ∈ ((I.rec7 l Z).what₂.Mtilde a).carrier, RowVal I l u a (((I.rec7 l Z).eMtTw u a).symm F)
end Rows
end GlobalTheory.PerQ
end


