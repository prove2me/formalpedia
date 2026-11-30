-- Prove2me | Definitions.hex_9b.hex_2d.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormalizedValuationMul
-- name    : Formalism_LocalToGlobal_ProjectiveLattices_NormalizedValuationMul
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T11:27:37.672973+00:00
-- url     : https://prove2.me/theorems/9b2d84f7-0050-4f3d-bfc5-a52c6ed3dcee
-- title:
--   Normalized Valuation Mul
-- statement:
--   Definitions and structural lemmas for Normalized Valuation Mul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/NormalizedValuationMul.lean

import Definitions.hex_6f.hex_d1.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_PublishedIntClosHolds
import Definitions.hex_7d.hex_3f.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExtendedPointBaseChange
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_94.hex_c2.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_ep_pos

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
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Gaps.EtaleWeightGaps NumberField IsDedekindDomain
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {E : PtExt X} {hM : IntAtExt X E}
  {ka wL wF : WeightFamilies.Wt D j} {G : GlobalFamilyData (xplus X E hM) ka wL wF} {la : HeightOneSpectrum (𝓞 B.KO)}
structure SecPt (ζ : PtsG G la) (y : E.Pt' la) where

  T : CDVR

  ep_pos : 0 < ep (unifO (xplus X E hM) la G.N) ζ

  ev : Rp (xplus X E hM) la G.N →+* T.Fr

  hv : ∀ (w : WeightFamilies.Wt D j) (F : B.Cusp j w), E.vAt' la y (X.inc w F) =
    nval T.V (ep (unifO (xplus X E hM) la G.N) ζ) (ev (emb (xplus X E hM) la G.N (X.inc w F)))

  onS : ∀ i : Fin (WeightFamilies.dimY D j), ev (sec (xplus X E hM) la G.w i.succ) = 0

  s0 : IsUnit (ev (sec (xplus X E hM) la G.w 0))

  ord : ∀ x : ↥(Frac0 (xplus X E hM) la G.w),
    toE (ord (unifO (xplus X E hM) la G.N) ζ (toOsK (xplus X E hM) la G.w x)) =
      nval T.V 1 (IsLocalization.Away.lift (sec (xplus X E hM) la G.w 0) s0 (x : Lw (xplus X E hM) la G.w))
structure FromW (ζ : PtsG G la) (y : E.Pt' la) extends SecPt ζ y where

  ι : Loc ζ →+* T.V

  loc : IsLocalHom ι
  unr : ∃ ϖ : Loc ζ, Irreducible ϖ ∧ Irreducible (ι ϖ)

  evW : ∀ (x : ↥(Frac0 (xplus X E hM) la G.w)) (a : ↥(As (Op (xplus X E hM) la G.N) (OsK (xplus X E hM) la G.w))),
    toOsK (xplus X E hM) la G.w x = (a : OsK (xplus X E hM) la G.w) →
    IsLocalization.Away.lift (sec (xplus X E hM) la G.w 0) toSecPt.s0 (x : Lw (xplus X E hM) la G.w) =
      algebraMap T.V T.Fr (ι (algebraMap _ (Loc ζ) a))
def SecPtSt (G : GlobalFamilyData (xplus X E hM) ka wL wF) (la : HeightOneSpectrum (𝓞 B.KO)) : Prop :=
  ∀ ζ : PtsG G la, ∃ y : E.Pt' la, Nonempty (SecPt ζ y)
def secQ (y : PtsG G la → E.Pt' la) (hs : ∀ ζ, SecPt ζ (y ζ)) (g0 : B.Cusp j wF) : LocalPointData G la where
  y ζ := .inr (y ζ)
  g0 := g0
  c ζ := vV (hs ζ).T.V ((hs ζ).ev (emb (xplus X E hM) la G.N (X.inc wF g0)))
def InTieSecSt : Prop :=
  ∀ (D : D7) (B : WeightFamilies.Prov D) (P : ModuliIntegralCharts.Prov D) (j : ℕ) (X : PJ D B P j) (E : PtExt X) (hM : IntAtExt X E)
    (ka wL wF : WeightFamilies.Wt D j) (G : GlobalFamilyData (xplus X E hM) ka wL wF) (la : HeightOneSpectrum (𝓞 B.KO)) (S : Scal B)
    (y : PtsG G la → E.Pt' la) (hs : ∀ ζ, SecPt ζ (y ζ)) (g0 : B.Cusp j wF),
    (∀ ζ, (xplus X E hM).depth S.sW wL la (.inr (y ζ)) =
      nval (hs ζ).T.V (ep (unifO (xplus X E hM) la G.N) ζ) ((hs ζ).ev (sec (xplus X E hM) la G.w 0))) →
    (j < D.R.m → ∀ ζ, (hs ζ).ev (emb (xplus X E hM) la G.N (X.inc _ G.et)) ≠ 0) →
    (∀ ζ, (hs ζ).ev (emb (xplus X E hM) la G.N (X.inc wF g0)) ≠ 0) →
    IsGen (OsK (xplus X E hM) la G.w) (resF G la g0) →
    (secQ y hs g0).InTie S
section Nval
variable {T : CDVR}
end Nval
section Lift
variable {ζ : PtsG G la} {y₀ : E.Pt' la} (h : SecPt ζ y₀)
abbrev SecPt.lift : Lw (xplus X E hM) la G.w →+* h.T.Fr :=
  IsLocalization.Away.lift (sec (xplus X E hM) la G.w 0) h.s0
end Lift
end Formalism.L2.Pj


