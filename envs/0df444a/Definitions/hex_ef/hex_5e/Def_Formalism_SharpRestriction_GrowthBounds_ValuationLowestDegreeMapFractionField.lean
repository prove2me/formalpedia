-- Prove2me | Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
-- name    : Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T07:11:45.080881+00:00
-- url     : https://prove2.me/theorems/ef5efa8c-c10f-41c3-b659-8c7190d34681
-- title:
--   Valuation Lowest Degree Map Fraction Field
-- statement:
--   Definitions and structural lemmas for Valuation Lowest Degree Map Fraction Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
open MvPolynomial
namespace Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G
section Base
variable {R R' : Type} [CommRing R] [CommRing R']
theorem genMat_map (f : R →+* R') (n : ℕ) : (MvPolynomial.map f).mapMatrix (genMat R n) = genMat R' n := by
  ext a b
  simp [genMat]
theorem genMat_det_map (f : R →+* R') (n : ℕ) : MvPolynomial.map f (genMat R n).det = (genMat R' n).det := by
  rw [RingHom.map_det, genMat_map]
def glMap (f : R →+* R') (n : ℕ) : GLCoord R n →+* GLCoord R' n :=
  IsLocalization.map (M := Submonoid.powers (genMat R n).det) (T := Submonoid.powers (genMat R' n).det)
    (GLCoord R' n) (MvPolynomial.map f) (by
      rintro x ⟨k, rfl⟩
      exact ⟨k, by simp [genMat_det_map]⟩)
def lMap (f : R →+* R') (n : ℕ) : GLLaurent R n →+* GLLaurent R' n := AddMonoidAlgebra.mapRingHom ℤ (glMap f n)
end Base
section Coord
variable {R : Type} [CommRing R]
def SuppIn {n : ℕ} (s : Set ℤ) (x : GLLaurent R n) : Prop := ∀ m, x.coeff m ≠ 0 → m ∈ s
end Coord
section Hom
open Classical in

def suppProj (R : Type) [CommRing R] {σ : Type} (s : Set (σ →₀ ℕ)) : MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  (basisMonomials σ R).constr R fun m => if m ∈ s then monomial m 1 else 0
def polComp (R : Type) [CommRing R] {ι : Type} (n : ℕ) (d : ι → ℕ) :
    MvPolynomial (ι × Fin n) R →ₗ[R] MvPolynomial (ι × Fin n) R :=
  suppProj R {m | ∀ i, multideg m i = d i}
end Hom
section SegT
open Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.CovariantDegrees
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r) (j : ℤ)
def pre {N : ℕ} (i : Fin (N + 1)) : Set (Fin N) := {k | k.val < i.val}
end SegT
section Empty
variable {R : Type} [CommRing R]
end Empty
section A3
open Formalism.MainNotions.CovariantDegrees
variable {R : Type} [CommRing R]
end A3
section Gen
end Gen
section W
open Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.CovariantDegrees
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r) (j : ℤ)
def segPairs0 [NeZero r] (K : ℕ) [NeZero K] (m : ℤ → ℤ) (th : ℤ → ℝ) :
    Set ((Fin (segN F j + 1) → Fin r → ℤ) × (Fin (segN F j + 1) → Fin K → ℤ)) :=
  {q | ∃ b' b'' : Fin (segN F j) → ℕ, (∃ P1 : PPath r (segN F j) (segLL F j) b', P1.mu = q.1) ∧
      (∃ P2 : PPath K (segN F j) (segLL F j) b'', P2.mu = q.2) ∧
      ∀ i : Fin (segN F j),
        (F.IsW j (segE F j i) → b'' i = 0) ∧
        (¬ F.IsW j (segE F j i) →
          (Even (segE F j i) → q.2 i.succ 0 + m (segE F j i) ≤ q.1 i.castSucc (lastIdx r)) ∧
          (¬ Even (segE F j i) → q.2 i.castSucc 0 + m (segE F j i) ≤ q.1 i.succ (lastIdx r)) ∧
          th (segE F j i) ≤ ((q.1 i.castSucc (lastIdx r) : ℤ) : ℝ))}
end W
section One
open Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.CovariantDegrees
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r) (j : ℤ)
def ordSet (K : ℕ) (o : ℤ → ℝ) : Set (ℤ × Fin (r + K) →₀ ℕ) :=
  {mm | ∀ x ∈ F.letters j, ¬ F.IsW j x → (ordDeg mm x : ℝ) ≤ o x}
end One
section Four0
open Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.CovariantDegrees
def biSet {N r K : ℕ} (b' b'' : Fin N → ℕ) : Set (Fin N × Fin (r + K) →₀ ℕ) :=
  {mm | ∀ i, ∑ c : Fin r, mm (i, Fin.castAdd K c) = b' i ∧ ∑ c : Fin K, mm (i, Fin.natAdd r c) = b'' i}
def biPol (R : Type) [CommRing R] {N r K : ℕ} (b' b'' : Fin N → ℕ) :
    Submodule R (MvPolynomial (Fin N × Fin (r + K)) R) := restrictSupport R (biSet b' b'')
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r) (j : ℤ)
open Classical in

def segL (m : ℤ → ℤ) (th : ℤ → ℝ) : List (PathInequality (segN F j)) :=
  (List.finRange (segN F j)).flatMap fun i =>
    if F.IsW j (segE F j i) then []
    else [if Even (segE F j i) then PathInequality.mix i.succ i.castSucc (m (segE F j i))
          else PathInequality.mix i.castSucc i.succ (m (segE F j i)), PathInequality.nuGe i.castSucc ⌈th (segE F j i)⌉]
def segPPB [NeZero r] (K : ℕ) [NeZero K] (m : ℤ → ℤ) (th : ℤ → ℝ) (B : Fin (segN F j) → ℕ) :
    Set ((Fin (segN F j + 1) → Fin r → ℤ) × (Fin (segN F j + 1) → Fin K → ℤ)) :=
  {q | (∃ P : PPath (r + K) (segN F j) (segLL F j) B, P.mu = joinPT q.1 q.2) ∧ ∀ e ∈ segL F j m th, e.Sat q.1 q.2}
def ordOK (o : ℤ → ℝ) (b' b'' : Fin (segN F j) → ℕ) : Prop :=
  ∀ i, (F.IsW j (segE F j i) → b'' i = 0) ∧
    (¬ F.IsW j (segE F j i) → (Even (segE F j i) → (b'' i : ℝ) ≤ o (segE F j i)) ∧
      (¬ Even (segE F j i) → (b' i : ℝ) ≤ o (segE F j i)))
end Four0
abbrev li_Idx (n N : ℕ) (LL : Letters (Fin N)) :=
  {x : (Fin (N + 1) → Fin n → ℤ) × (ℤ → Finset (Fin n)) //
    (∃ B : Fin N → ℕ, ∃ P : PPath n N LL B, P.mu = x.1) ∧ IsSt x.1 x.2}
section Sat
open Formalism.MainNotions.SelectionLemmas
end Sat
section Fin1
open Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.CovariantDegrees
def SpaceStatementAtRing (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] : Prop :=
  ∀ (n' r K : ℕ) [NeZero n'] [NeZero r] [NeZero K]
    (F : Frames n' r) (L₁ N₁ : ℕ) (j : ℤ) (m : ℤ → ℤ) (th o : ℤ → ℝ),
  F.Valid L₁ N₁ → segN F j + r ≤ K → (∀ x, 0 ≤ m x) →
  XX' O r K F j m th o =
    Submodule.map (segRen F j O (r + K)).toLinearMap (Formalism.MainNotions.CovariantDegrees.XXZ O (segPairs F j K m th o)) ∧
  LinearIndependent O (fun x : {x : ((Fin (segN F j + 1) → Fin r → ℤ) × (Fin (segN F j + 1) → Fin K → ℤ)) ×
        ((ℤ → Finset (Fin r)) × (ℤ → Finset (Fin K))) //
        x.1 ∈ segPairsAll F j K ∧ IsSt x.1.1 x.2.1 ∧ IsSt x.1.2 x.2.2} =>
      segRen F j O (r + K) (PsiPl O x.1.1.1 x.1.2.1 * PsiTan O x.1.1.2 x.1.2.2)) ∧
  Formalism.MainNotions.CovariantDegrees.Saturated (XX' O r K F j m th o) ∧
  (CharZero O → (XX' O r K F j m th o : Set (SegRing O r K)) =
    {f | MvPolynomial.map (algebraMap O (KK O)) f ∈ Submodule.map (segRen F j (KK O) (r + K)).toLinearMap
      (⨆ q ∈ segPairs F j K m th o, Formalism.MainNotions.CovariantDegrees.jointType (KK O) (segLL F j) q.1 q.2)}) ∧
  (∀ (A : MvPolynomial (ℤ × Fin r) O) (G : MvPolynomial (ℤ × Fin K) O) (M : ℤ → ℤ),
    A ∈ supported O {v : ℤ × Fin r | v.1 ∈ F.letters j} →
    G ∈ supported O {v : ℤ × Fin K | v.1 ∈ F.letters j ∧ ¬ F.IsW j v.1} →
    (∀ x ∈ F.letters j, ¬ F.IsW j x →
      (Even x → lam1S LZ {y | y ≤ x} G ≤ ((M x : ℤ) : WithBot ℤ) ∧
          ((M x + m x : ℤ) : WithTop ℤ) ≤ valS LZ {y | y < x} A) ∧
      (¬ Even x → lam1S LZ {y | y < x} G ≤ ((M x : ℤ) : WithBot ℤ) ∧
          ((M x + m x : ℤ) : WithTop ℤ) ≤ valS LZ {y | y ≤ x} A) ∧
      geR (valS LZ {y | y < x} A) (th x)) →
    (∀ mm ∈ (plEmb O r K A * nmEmb O r K G).support, ∀ x ∈ F.letters j, ¬ F.IsW j x → (ordDeg mm x : ℝ) ≤ o x) →
    plEmb O r K A * nmEmb O r K G ∈ XX' O r K F j m th o) ∧
  (∀ (A : MvPolynomial (ℤ × Fin r) (FF O)) (G : MvPolynomial (ℤ × Fin K) (FF O)) (M : ℤ → ℤ),
    A ∈ supported (FF O) {v : ℤ × Fin r | v.1 ∈ F.letters j} →
    G ∈ supported (FF O) {v : ℤ × Fin K | v.1 ∈ F.letters j ∧ ¬ F.IsW j v.1} →
    (∀ x ∈ F.letters j, ¬ F.IsW j x →
      (Even x → lam1S LZ {y | y ≤ x} G ≤ ((M x : ℤ) : WithBot ℤ) ∧
          ((M x + m x : ℤ) : WithTop ℤ) ≤ valS LZ {y | y < x} A) ∧
      (¬ Even x → lam1S LZ {y | y < x} G ≤ ((M x : ℤ) : WithBot ℤ) ∧
          ((M x + m x : ℤ) : WithTop ℤ) ≤ valS LZ {y | y ≤ x} A) ∧
      geR (valS LZ {y | y < x} A) (th x)) →
    (∀ mm ∈ (plEmb (FF O) r K A * nmEmb (FF O) r K G).support, ∀ x ∈ F.letters j, ¬ F.IsW j x →
      (ordDeg mm x : ℝ) ≤ o x) →
    ∃ P ∈ XX' O r K F j m th o,
      MvPolynomial.map (IsLocalRing.residue O) P = plEmb (FF O) r K A * nmEmb (FF O) r K G)
def StandardBasisAllData (R : Type) [CommRing R] : Prop :=
  ∀ (N n : ℕ) [NeZero n] (LL : Letters (Fin N)) (B : Fin N → ℕ) (th M : Fin N → ℤ), A3at R N n LL B th M
def FourthClauseAtRing (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] : Prop :=
  ∀ (n' r K : ℕ) [NeZero n'] [NeZero r] [NeZero K]
    (F : Frames n' r) (L₁ N₁ : ℕ) (j : ℤ) (m : ℤ → ℤ) (th o : ℤ → ℝ),
  F.Valid L₁ N₁ → segN F j + r ≤ K → (∀ x, 0 ≤ m x) →
  (CharZero O → (XX' O r K F j m th o : Set (SegRing O r K)) =
    {f | MvPolynomial.map (algebraMap O (KK O)) f ∈ Submodule.map (segRen F j (KK O) (r + K)).toLinearMap
      (⨆ q ∈ segPairs F j K m th o, Formalism.MainNotions.CovariantDegrees.jointType (KK O) (segLL F j) q.1 q.2)})
end Fin1
section Comb
open Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.CovariantDegrees
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r) (j : ℤ)
end Comb
section Jone
open Formalism.MainNotions.CovariantDegrees
variable {Fd : Type} [Field Fd] {N m k : ℕ}
open Classical in

def jone_w (LL : Letters (Fin N)) (S : Set (Fin N)) (e : Fin m → Fin k) : Fin N × Fin k → ℤ :=
  fun v => if v.1 ∈ S ∧ v.2 ∈ Set.range e then (if LL.vec v.1 then 1 else -1) else 0
end Jone
section Proj
open Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.CovariantDegrees
def proj_HasPaths {N r K : ℕ} (LL : Letters (Fin N))
    (q : (Fin (N + 1) → Fin r → ℤ) × (Fin (N + 1) → Fin K → ℤ)) : Prop :=
  ∃ b' b'' : Fin N → ℕ, (∃ P1 : PPath r N LL b', P1.mu = q.1) ∧ ∃ P2 : PPath K N LL b'', P2.mu = q.2
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r) (j : ℤ)
end Proj
section Fin2
open Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.CovariantDegrees
def LastInequalityClause (O : Type) [CommRing O] [IsDomain O] : Prop :=
  ∀ (N r K : ℕ) [NeZero r] [NeZero K] (LL : Letters (Fin N)) (B : Fin N → ℕ), N + r ≤ K → ∀ L : List (PathInequality N),
    (XXZ O {q : (Fin (N + 1) → Fin r → ℤ) × (Fin (N + 1) → Fin K → ℤ) |
        (∃ P : PPath (r + K) N LL B, P.mu = joinPT q.1 q.2) ∧ ∀ e ∈ L, e.Sat q.1 q.2} : Set _) =
      {f | MvPolynomial.map (algebraMap O (KK O)) f ∈
        ⨆ q ∈ {q : (Fin (N + 1) → Fin r → ℤ) × (Fin (N + 1) → Fin K → ℤ) |
          (∃ P : PPath (r + K) N LL B, P.mu = joinPT q.1 q.2) ∧ ∀ e ∈ L, e.Sat q.1 q.2}, jointType (KK O) LL q.1 q.2}
end Fin2
section Fin3
open Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.CovariantDegrees
end Fin3
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
namespace Formalism.MainNotions.G.Joints
end Formalism.MainNotions.G.Joints


