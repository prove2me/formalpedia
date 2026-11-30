-- Prove2me | Definitions.hex_6f.hex_d1.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_PublishedIntClosHolds
-- name    : Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_PublishedIntClosHolds
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T11:02:59.890054+00:00
-- url     : https://prove2.me/theorems/6fd1d4b4-499b-56c4-8d38-26b9c43c1f24
-- title:
--   Published Int Clos Holds
-- statement:
--   Definitions and structural lemmas for Published Int Clos Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/PublishedIntClosHolds.lean

import Definitions.hex_2e.hex_75.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_GlobalFamilyData
import Definitions.hex_76.hex_1d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_RestrictionEqZeroIffMemVanishingFiltration
import Definitions.hex_49.hex_ee.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_HasseKpAlgebraMapKl
import Definitions.hex_ca.hex_8c.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IsIntegralOfAll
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
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
def PublishedIntClos : Prop :=
  ∀ (O K A : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
    [IsFractionRing O K] [CharZero K] [CommRing A] [Algebra K A] [Algebra O A] [IsScalarTower O K A]
    [FiniteDimensional K A] [IsReduced A],
    Module.Finite O ↥(As O A) ∧ ∀ ζ : Pts O A, IsDVRAt ζ
def unif (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) : X.Ol la :=
  Classical.choose (IsDiscreteValuationRing.exists_irreducible (X.Ol la))
def unifO (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) (N : ℕ) : Op X la N :=
  algebraMap (X.Ol la) (Op X la N) (unif X la)
def toE : WithTop ℤ → EReal
  | ⊤ => ⊤
  | (n : ℤ) => ((n : ℝ) : EReal)
variable {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}
abbrev PtsG (G : GlobalFamilyData X ka wL wF) (la : HeightOneSpectrum (𝓞 B.KO)) := Pts (Op X la G.N) (OsK X la G.w)
def resF (G : GlobalFamilyData X ka wL wF) (la : HeightOneSpectrum (𝓞 B.KO)) (F : B.Cusp j wF) : SectionSheafQuotient X la G.w wF :=
  rho0 X la G.w wF ⟨emb X la G.N (X.inc wF F), emb_mem_Vw X la G.N wF F⟩
def tL (G : GlobalFamilyData X ka wL wF) (la : HeightOneSpectrum (𝓞 B.KO)) (i : Fin G.del) : SectionSheafQuotient X la G.w wF := resF G la (G.th' i)
def InBasis (G : GlobalFamilyData X ka wL wF) (la : HeightOneSpectrum (𝓞 B.KO)) : Prop :=
  LinearIndependent (Kp X la G.N) (tL G la) ∧ Submodule.span (Kp X la G.N) (Set.range (tL G la)) = ⊤
def zK (G : GlobalFamilyData X ka wL wF) (la : HeightOneSpectrum (𝓞 B.KO)) (k : Fin G.rz) : Rp X la G.N :=
  secPow X la G.w (G.alz k) * emb X la G.N (X.inc _ (G.th0 k))
def InContain (G : GlobalFamilyData X ka wL wF) (la : HeightOneSpectrum (𝓞 B.KO)) (S : Scal B) (CRm : ℝ) (T : ℕ) (c : ℝ) : Prop :=
  Submodule.span (Kp X la G.N)
      {v | ∃ (al : Fin (WeightFamilies.dimY D j) → ℕ) (θ : B.Cusp j (X.wF0 wL wF)), ∑ i, al i = a0 D j T ∧
          θ ∈ X.Thc S.s0 (X.wF0 wL wF) ∧ v = secPow X la G.w al * emb X la G.N (X.inc _ θ)} ≤
    Submodule.span (Kp X la G.N) (Set.range (zK G la)) ∧
  Submodule.span (Kp X la G.N) ((fun F => emb X la G.N (X.inc ka F)) '' (WeightFamilies.MggK B CRm T c j ka : Set (B.Cusp j ka))) ≤
    Submodule.span (Kp X la G.N)
      ({v | ∃ (al : Fin (WeightFamilies.dimY D j) → ℕ) (i : Fin G.del), ∑ i, al i < a0 D j T ∧
          v = secPow X la G.w al * sec X la G.w 0 ^ (T - ∑ i, al i) * emb X la G.N (X.inc wF (G.th' i))} ∪
       Set.range (zK G la))
structure LocalPointData (G : GlobalFamilyData X ka wL wF) (la : HeightOneSpectrum (𝓞 B.KO)) where
  y : PtsG G la → X.Pt la
  g0 : B.Cusp j wF
  c : PtsG G la → ℤ
namespace LocalPointData
variable {G : GlobalFamilyData X ka wL wF} {la : HeightOneSpectrum (𝓞 B.KO)} (Q : LocalPointData G la)
def e : SectionSheafQuotient X la G.w wF := resF G la Q.g0
def ordA (ζ : PtsG G la) (a : SectionSheafQuotient X la G.w wF) : WithTop ℤ := ordV (unifO X la G.N) ζ Q.e Q.c a
def A0 : Submodule (Op X la G.N) (SectionSheafQuotient X la G.w wF) := ballO (unifO X la G.N) Q.e Q.c
def Ila : ℕ∞ :=
  Module.length (Op X la G.N) (↥Q.A0 ⧸ (Submodule.span (Op X la G.N) (Set.range (tL G la))).comap Q.A0.subtype)
def nu (S : Scal B) (ζ : PtsG G la) : ℝ := (X.depth S.sW wL la (Q.y ζ)).toReal
def Net : ℝ :=
  ∑ᶠ ζ, (ep (unifO X la G.N) ζ : ℝ) * fdeg ζ * (X.vAt la (Q.y ζ) (X.inc _ G.et)).toReal
def AAp (T : ℕ) (m : PtsG G la → ℕ) : Submodule (Op X la G.N) (WK X la G.w wF (a0 D j T)) :=
  Submodule.span (Op X la G.N) ((toWK X la G.w wF (a0 D j T)) '' {x : ↥(HK X la G.w wF) |
    ∃ hx : ∀ β : Idx D j G.N →₀ ℕ, β.sum (fun _ n => n) ≤ a0 D j T - 1 →
        hasse X la G.w β (x : Lw X la G.w) ∈ HK X la G.w wF,
      ∀ β hβ ζ, ((-(m ζ : ℤ) : ℤ) : WithTop ℤ) ≤ Q.ordA ζ (toA0K X la G.w wF ⟨hasse X la G.w β (x : Lw X la G.w), hx β hβ⟩)})
def mm (S : Scal B) (T e : ℕ) (ζ : PtsG G la) : ℕ :=
  (max 0 ⌈(ep (unifO X la G.N) ζ : ℝ) * ((T : ℝ) * Q.nu S ζ - (e : ℝ))⌉).toNat
def AA (T : ℕ) := Q.AAp T (fun _ => 0)
def InCurve : Prop :=
  FiniteDimensional (Kp X la G.N) (OsK X la G.w) ∧ IsReduced (OsK X la G.w) ∧ IsGen (OsK X la G.w) Q.e
def InTie (S : Scal B) : Prop :=
  ∀ ζ : PtsG G la,
    X.depth S.sW wL la (Q.y ζ) ≠ ⊤ ∧ X.depth S.sW wL la (Q.y ζ) ≠ ⊥ ∧
    (j < D.R.m → X.vAt la (Q.y ζ) (X.inc _ G.et) ≠ ⊤) ∧
    (∃ n : ℤ, (ep (unifO X la G.N) ζ : ℝ) * Q.nu S ζ = n) ∧
    (((Q.c ζ : ℝ) : EReal) = (ep (unifO X la G.N) ζ : EReal) * X.vAt la (Q.y ζ) (X.inc wF Q.g0)) ∧
    (∀ (k : ℕ) (g : B.Cusp j (addL (wt0 D j) wL k)),
      toE (ord (unifO X la G.N) ζ (toOsK X la G.w
        (fr0 X la G.w k ⟨emb X la G.N (X.inc _ g), emb_mem_Vw X la G.N _ g⟩))) =
      (ep (unifO X la G.N) ζ : EReal) *
        (X.vAt la (Q.y ζ) (X.inc _ g) - (k : EReal) * X.depth S.sW wL la (Q.y ζ))) ∧
    (∀ (k : ℕ) (g : B.Cusp j (addL wF wL k)),
      toE (Q.ordA ζ (toA0K X la G.w wF (toHK X la G.w wF k ⟨emb X la G.N (X.inc _ g), emb_mem_Vw X la G.N _ g⟩))) =
      (ep (unifO X la G.N) ζ : EReal) *
        (X.vAt la (Q.y ζ) (X.inc _ g) - (k : EReal) * X.depth S.sW wL la (Q.y ζ)))
def Ok (S : Scal B) (CRm : ℝ) (T : ℕ) (c : ℝ) : Prop :=
  InBasis G la ∧ Q.InCurve ∧ Q.InTie S ∧ InContain G la S CRm T c
end LocalPointData
def rLa {G : GlobalFamilyData X ka wL wF} {la : HeightOneSpectrum (𝓞 B.KO)} (Q : LocalPointData G la) (CRm : ℝ) (T : ℕ) (c : ℝ) : ℝ :=
  (Nat.choose (T - 1) (WeightFamilies.dimY D j) : ℝ) *
      ((Q.Ila.toNat : ℝ) + (if j < D.R.m then (T : ℝ) * (max 0 c / (2 * (G.iet : ℝ))) * Q.Net else 0)) +
    (Formalism.MainNotions.Gaps.SizeBoundsAlt.gaussC (B.Mlat j ka) G.zc la : ℝ) +
    ((WeightFamilies.lenAt B la (WeightFamilies.Qm B CRm T c j ka ⧸ Submodule.span (𝓞 B.KO)
      (Set.range fun i : Fin G.rq => (Submodule.Quotient.mk (G.th i) : WeightFamilies.Qm B CRm T c j ka)))).toNat : ℝ)
def Heights {G : GlobalFamilyData X ka wL wF} (Qf : ∀ la, LocalPointData G la) (Gc PH Prw Pet : ℝ) : Prop :=
  (∀ la, (Qf la).Ila ≠ ⊤) ∧ Summable (fun la => ((Qf la).Ila.toNat : ℝ) * X.lN la) ∧
  2 * (∑' la, ((Qf la).Ila.toNat : ℝ) * X.lN la) ≤
    (G.del : ℝ) * Real.log G.del + 2 * ∑ i, WeightFamilies.meanLogSup B (G.th' i) +
      8 / 3 * (WeightFamilies.dimY D j : ℝ) * ((WeightFamilies.dimY D j : ℝ) + 4) * G.del * Prw * wL.size +
      2 * ((WeightFamilies.dimY D j : ℝ) + 4) * ((WeightFamilies.dimY D j : ℝ) + 1) * G.del * (2 * Gc + 6 * PH) * wL.size ∧
  (j < D.R.m → Summable (fun la => (Qf la).Net * X.lN la) ∧
    (∑' la, (Qf la).Net * X.lN la) / (G.iet : ℝ) ≤
      g0 D * (((WeightFamilies.dimY D j : ℝ) + 1) * G.del * (2 * Gc + 6 * PH) * wL.size +
        4 / 3 * (WeightFamilies.dimY D j : ℝ) * G.del * Prw * wL.size) + G.del * Pet)
def Conclusion1Of2 : Prop :=
  ∀ (large₂ : SizeData₂ D) (X : Prov D B P) (K : KAdm) (H : KHyp) (Ch Ah Cq Aq C2 A2 CR CT : ℝ),
    AdmW large₂ X K H Ch Ah Cq Aq → WeightFamilies.TransferenceTheoremCond →
    (∀ j (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) (S : Scal B) (ka wL wF : WeightFamilies.Wt D j) (T nP nW : ℕ) (h0 : ℝ)
        (nus : HeightOneSpectrum (𝓞 B.KO) → ℝ),
      Hyp large₂ (X j h1 h2) H C2 A2 CR 0 CT S ka wL wF T nP nW h0 nus →
      ∃ (G : GlobalFamilyData (X j h1 h2) ka wL wF) (Gc PH Prw Pet Pd : ℝ),
        G.Tied large₂ S K.CRm T (cc D large₂ C2 A2 CR wL) Gc Prw Ch Ah K.Cf K.Af ∧
        DeepIn (X j h1 h2) ka large₂ K.CG K.AG Pd ∧
        Shares D wL G.del G.rz G.rq ((X j h1 h2).rk ka (B.Mlat j ka)) T K.CRm (cc D large₂ C2 A2 CR wL) ∧
        PolyDom (j := j) D B large₂ K H C2 A2 CR Ch Ah Cq Aq Gc PH Prw Pet Pd ka ∧
        ∃ Qf : ∀ la, LocalPointData G la,
          (∀ la, (Qf la).Ok S K.CRm T (cc D large₂ C2 A2 CR wL)) ∧ Heights Qf Gc PH Prw Pet) →
    Conclusion1 large₂ X H C2 A2 CR CT
end Formalism.MainNotions.Gaps.EtaleWeightGaps


