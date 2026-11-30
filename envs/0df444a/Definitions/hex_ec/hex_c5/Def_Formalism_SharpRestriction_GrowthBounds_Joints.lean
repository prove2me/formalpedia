-- Prove2me | Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
-- name    : Formalism_SharpRestriction_GrowthBounds_Joints
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T08:33:20.542075+00:00
-- url     : https://prove2.me/theorems/ecc57bfc-10fd-4a72-a1e0-72d2faf03e25
-- title:
--   Joints
-- statement:
--   Definitions and structural lemmas for Joints, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/Joints.lean

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_a4.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_CovariantDegrees
import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_85.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSystems
import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_25.hex_d9.Def_Formalism_SharpRestriction_GrowthBounds_ConclusionA2
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_b4.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_DefsInst
import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_3d.hex_41.Def_Formalism_LocalRingCardinality_ColumnWeightSpreadOffTop
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G
namespace Formalism.MainNotions.G.Joints
def PolIsoDecomp : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (ι : Type) [Fintype ι] (LL : Letters ι) (r : ℕ) [NeZero r] (S : Set ι),
    ∃ e : (Fin r → ℤ) → Module.End K (MvPolynomial (ι × Fin r) K),
      (∀ mu, IsIsoProj (glOps K r LL S) mu (e mu)) ∧
      ∀ G : MvPolynomial (ι × Fin r) K, ∃ T : Finset (Fin r → ℤ),
        G = ∑ mu ∈ T, e mu G ∧ ∀ mu, e mu G ∈ isoSub (glOps K r LL S) mu
open Formalism.MainNotions.G MvPolynomial
open Formalism.MainNotions.G Formalism.BasicNotions
section P13B
open Formalism.MainNotions.flipOneThree
def orbitLocalData (p n' m : ℕ) (TT : Finset (Fin n')) (G' N₁ : ℕ) (Y Yb : ℝ) (a : ℕ) (b' bl bu : ℝ) (ccl Dp cStar : ℕ)
    (aT bT : Fin n' → ℕ) (c : ℕ) : Formalism.MainNotions.ColumnSystems.Loc :=
  { p := p, n' := n', m := m, TT := TT, aT := aT, bT := bT, a := a, b' := b', Y := Y, Yb := Yb, N1 := N₁, G' := G',
    bl := bl, bh := bu, ccl := ccl, DLP := Dp, cs := cStar, c := c }
example (X : Formalism.MainNotions.flipOneThree.Inst) (C₀ CA CE1 CE2 Cm : ℝ) (aT : Fin X.L.n' → ℕ) :
    kapTI X.O C₀ CA CE1 CE2 Cm X.L.p X.L.n' X.L.m X.L.TT X.L.G' X.L.N1 X.L.Y X.L.a X.L.b' X.L.c aT X.L.bT X.j =
      Formalism.MainNotions.G.kapT X.O X.p X.r (X.S C₀ CE1 CE2) (X.L.m0 Cm) (depthD CA X.p X.L.a X.Nt X.N₁ X.r X.L.Y)
        (segATop X.L.TT aT X.j) (segAPlus X.L.TT aT X.j) := rfl
end P13B
open Formalism.MainNotions.G Formalism.BasicNotions
def ibW (D : D7) (K : Consts) (s : Scale) : ℝ := Nstar D s * s.x ^ s.eps * La K s * s.b' / D.R.k
def OrbitSegs (D : D7) (L : SizeData₂ D) : Prop :=
  ∀ (n' : ℕ) (TT : Finset (Fin n')),
    IsGoodOrbit n' TT (L2 D L.sc) (KG L.sc) (rG L.sc) L.sc.delta1 (hG L.sc) L.sc.x →
    L2 D L.sc < goodU L.sc.delta1 → 3 * Gp L.sc ≤ n' →
    (∃ x ∈ TT, IsTypeV x) ∧ 2 ≤ numSeg TT ∧ Formalism.MainNotions.flipOneThree.EvenGapHyp TT (Gp L.sc) (N1 L.sc)
section LogVal
open Formalism.MainNotions.CovariantDegrees
end LogVal
open Formalism.MainNotions.G Formalism.BasicNotions Formalism.GradedWeylDivisibility
def wExp (p m : ℕ) (lam : Fin (m + 1) → ℤ) : ℕ := N0 (m + 1) * deF p (m + 1) (ellWt lam)
def WeylSandwichG (D : D7) : Prop :=
  ∀ (u : D.what₂.Word) (w : D.what₂.places.Pl) (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)),
    ∀ (m : ℕ) (lam : Fin (m + 1) → ℤ) (Λ : Submodule (D.gat u w hg).O (Fin (m + 1) → (D.gat u w hg).Kf)),
      (∀ x ∈ H0 (D.gat u w hg).O m lam Λ,
        (((D.what₂.places.resChar w : ℕ) : (D.gat u w hg).O) ^ wExp (D.what₂.places.resChar w) m lam) • x ∈
          Dl0 (D.gat u w hg).O m lam Λ) ∧
      Dl0 (D.gat u w hg).O m lam Λ ≤ H0 (D.gat u w hg).O m lam Λ
def ExpBoundG (D : D7) {L : SizeData₂ D} (X : Inst D L) : Prop :=
  ∀ (u : D.what₂.Word) (w : D.what₂.places.Pl) (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)),
    ∑ v, ∑ s : Fin ((D.gat u w hg).P.n' v),
      wExp (D.what₂.places.resChar w) (D.gat u w hg).P.m (lamAt ((D.gat u w hg).P.lam0 v) s) ≤
        X.ep (D.what₂.places.resChar w)
def ModelSandwichG (D : D7) : Prop :=
  ∀ (u : D.what₂.Word) (w : D.what₂.places.Pl) (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w))
    (m : ℕ) (lam : Fin (m + 1) → ℤ), Antitone lam →
    (∀ x ∈ Submodule.map (MvPolynomial.mapAlgHom (Algebra.ofId (D.gat u w hg).O (D.gat u w hg).Kf)).toLinearMap
        (dualWeyl (D.gat u w hg).O (m + 1) (m + 1) (nuOf lam)),
      (((D.what₂.places.resChar w : ℕ) : (D.gat u w hg).O) ^ wExp (D.what₂.places.resChar w) m lam) • x ∈
        Submodule.map (MvPolynomial.mapAlgHom (Algebra.ofId (D.gat u w hg).O (D.gat u w hg).Kf)).toLinearMap
          (weyl (D.gat u w hg).O (m + 1) (m + 1) le_rfl (nuOf lam))) ∧
    Submodule.map (MvPolynomial.mapAlgHom (Algebra.ofId (D.gat u w hg).O (D.gat u w hg).Kf)).toLinearMap
        (weyl (D.gat u w hg).O (m + 1) (m + 1) le_rfl (nuOf lam)) ≤
      Submodule.map (MvPolynomial.mapAlgHom (Algebra.ofId (D.gat u w hg).O (D.gat u w hg).Kf)).toLinearMap
        (dualWeyl (D.gat u w hg).O (m + 1) (m + 1) (nuOf lam))
open Formalism.MainNotions.G Formalism.BasicNotions
def TiedSys (D : D7) (Y : LatInst D) (u : D.what₂.Word) (w : D.what₂.places.Pl)
    (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) [Fact (D.what₂.places.resChar w).Prime]
    (LinearSubstitution : Formalism.MainNotions.FormalGroupSystem.Sys (D.what₂.places.resChar w)) : Prop :=
  ∃ std vp unif eO eO_spec dG dG_spec om,
    LinearSubstitution = Formalism.MainNotions.FormalGroupSystem.Sys.mk (D.gat u w hg) (Y.Fl u w hg) (Y.Lv u w hg) (Y.Ch u w hg) std vp unif eO eO_spec dG
                      dG_spec om
def SysU (D : D7) (L : SizeData₂ D) (X : Inst D L) (Y : LatInst D) (low : D.what₂.Word → D.what₂.places.Pl → ℝ) : Prop :=
  ∀ hT : GatTies D, LatTied hT X Y → ∀ (u : D.what₂.Word) (w : D.what₂.places.Pl)
      (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)),
      ∃ (_ : Fact (D.what₂.places.resChar w).Prime) (std : _) (vp : _) (unif : _) (eO : _) (eO_spec : _) (dG : _)
        (dG_spec : _) (om : _) (Y5 : Formalism.MainNotions.FormalGroupSystem.Pend (Formalism.MainNotions.FormalGroupSystem.Sys.mk (D.gat u w hg) (Y.Fl u w hg) (Y.Lv u w hg)
          (Y.Ch u w hg) std vp unif eO eO_spec dG dG_spec om)),
        Formalism.MainNotions.FormalGroupSystem.VolumeRatio₂ D _ Y5 ∧ Formalism.MainNotions.FormalGroupSystem.adm11 D _ Y5 ∧ Formalism.MainNotions.FormalGroupSystem.LowTermBound D _ Y5 ∧
        Function.Injective (algebraMap (D.gat u w hg).O (D.gat u w hg).Kf) ∧
        ∃ Fn : Fin (D.gat u w hg).P.nV → ℕ → ℝ,
          (∀ v, v ∉ (reps X (D.what₂.places.resChar w)).image (Y.vOf u w hg) → ∀ j < D.R.m, Y5.LowAt j v (Fn v (j + 1))) ∧
          low u w ≤ (∑ j ∈ Finset.Icc 1 D.R.m, ∑ v ∈ Finset.univ \ (reps X (D.what₂.places.resChar w)).image (Y.vOf u w hg),
            Fn v j) - ∑ j ∈ Finset.range D.R.m, (dG j : ℝ)
open Formalism.MainNotions.G Formalism.BasicNotions
open Formalism.MainNotions.G Formalism.BasicNotions
def StdSubAt (D : D7) : Prop :=
  ∀ (u : D.what₂.Word) (w : D.what₂.places.Pl) (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w))
    (v : Fin (D.gat u w hg).P.nV),
    ∃ (Os Ks : Type) (_ : CommRing Os) (_ : IsDomain Os) (_ : IsDiscreteValuationRing Os) (_ : Field Ks)
      (_ : Algebra Os Ks) (ιs : (D.gat u w hg).P.Qq v →+* Ks) (js : (D.gat u w hg).P.W v →+* Os) (ws : Os)
      (φ : Os →+* (D.gat u w hg).O) (φK : Ks →+* (D.gat u w hg).Kf),
      (∀ x : Os, φK (algebraMap Os Ks x) = algebraMap (D.gat u w hg).O (D.gat u w hg).Kf (φ x)) ∧ φ.Finite ∧
      UnramifiedQuadraticSetting (D.what₂.places.resChar w) ((D.gat u w hg).P.n' v) ((D.gat u w hg).P.W v) ((D.gat u w hg).P.Qq v)
        Os Ks ιs ((D.gat u w hg).P.σ v) js ws ∧
      φK.comp ιs = (D.gat u w hg).P.ι v ∧ φ.comp js = (D.gat u w hg).P.j v ∧ φ ws = (D.gat u w hg).P.w
def HypIAt (D : D7) (L : SizeData₂ D) (X : Inst D L) (K : Consts) : Prop :=
  ∀ p, Cand D L K p → L.sc.p0 D.R.k ≤ (p : ℝ) → ∀ t0 ∈ goodReps X p,
    L2 D L.sc < goodU L.sc.delta1 ∧ 3 * Gp L.sc ≤ addOrderOf (hP D p) ∧
    Formalism.MainNotions.AuxBlock8.HypI D L K p (addOrderOf (hP D p)) (topsPos D p t0).card ∧
    ∀ s ∈ topsPos D p t0, wPos D p t0 (aL L) s ∈ winA D L.sc ∧ wPos D p t0 (bL L) s ∈ winB D K L.sc
def HypIIAt (D : D7) (L : SizeData₂ D) (X : Inst D L) (K : Consts) : Prop :=
  ∀ p, Cand D L K p → (p : ℝ) < L.sc.p0 D.R.k → ∀ t0 ∈ goodReps X p,
    2 * L1 D L.sc p ≤ L2 D L.sc ∧ L2 D L.sc < goodU L.sc.delta1 ∧ 3 * Gp L.sc ≤ addOrderOf (hP D p) ∧
    ((topsPos D p t0).card : ℝ) ≤ NplusF L.sc (addOrderOf (hP D p)) ∧
    (∀ s ∈ topsPos D p t0, wPos D p t0 (aL L) s ∈ winA D L.sc ∧ wPos D p t0 (bL L) s ∈ winB D K L.sc) ∧
    (∀ s ∈ topsPos D p t0, (L.sc.a - cG L) + (⌊cG L⌋₊ : ℝ) ≤ (wPos D p t0 (aL L) s : ℝ) ∧
      (wPos D p t0 (aL L) s : ℝ) ≤ 2 * (L.sc.a - cG L) - (⌊cG L⌋₊ : ℝ) ∧
      (wPos D p t0 (bL L) s : ℝ) + 2 * (⌊cG L⌋₊ : ℝ) ≤ c0num L) ∧
    13 ≤ p ∧ 2 ≤ rG L.sc ∧ N1 L.sc ^ 2 ≤ rG L.sc * (topsPos D p t0).card ∧
    (rG L.sc : ℝ) ≤ L.sc.x ^ Scale.A ∧
    (D.R.k : ℝ) ^ 2 * L.sc.x ^ (3 * Scale.A) ≤ (p : ℝ) ^ ((L1 D L.sc p : ℤ) - 1) ∧
    256 * (D.R.k : ℝ) ^ 2 * ((topsPos D p t0).card : ℝ) * (L.sc.x ^ Scale.A) ^ 2 ≤
      (D.R.k : ℝ) ^ 2 * L.sc.x ^ (3 * Scale.A) ∧
    N1 L.sc + 2 * rG L.sc + rG L.sc ≤ D.R.k ∧
    K.kII' * (N1 L.sc : ℝ) ^ 2 * Real.log L.sc.a ≤ D.R.k ∧
    K.szII * (D.R.k : ℝ) ^ 3 * (rG L.sc : ℝ) ^ 2 * ((topsPos D p t0).card : ℝ) * Qp L.sc p ^ 5 *
        ((8 * ((DIIf K L p (addOrderOf (hP D p)) : ℝ) + 1)) +
          ((rG L.sc : ℝ) * ((topsPos D p t0).card : ℝ) * c0num L +
            2 * (rG L.sc : ℝ) * ((addOrderOf (hP D p) : ℕ) : ℝ) * cG L)) *
        L.sc.x ^ Scale.A ≤ L.sc.a - cG L
end Formalism.MainNotions.G.Joints


