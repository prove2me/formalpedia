-- Prove2me | Definitions.hex_3a.hex_be.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ExistsEigv
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ExistsEigv
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T10:36:00.004643+00:00
-- url     : https://prove2.me/theorems/3abec704-8ddc-5932-aed2-396f249c3e10
-- title:
--   Exists Eigv
-- statement:
--   Definitions and structural lemmas for Exists Eigv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/ExistsEigv.lean

import Definitions.hex_e9.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SetupEig
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_GalOfCusp_IsConjDual_trace
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_08.hex_e4.Thm_GlobalTheory_SmGL_IsProductIso_comm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Classical
namespace PositivityTheory.Rg.BcB.F.U
open PositivityTheory.Rg.BcB.F.Eig
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
structure UFam (S : Set (Pl E)) (lam : InfinitePlace E → DomWeight n) (K' : ∀ w : Pl E, Subgroup (UL n w)) : Type 1 where
  ι : Type
  [ft : Fintype ι]
  π : ι → Submodule ℂ (UA E n → ℂ)
  σ : ι → ∀ w : Pl E, SmIrr (UL n w)
  comp : ∀ i, IsAutRepU (π i) ∧ (∀ v, HasWeightAt (π i) v.embedding (lam v)) ∧ HasLevel S (π i) K' ∧
    ∀ w ∈ S, IsCompU (π i) w (σ i w) ∧ fixed (σ i w).ρ (K' w) ≠ ⊥ ∧
      ∀ U : Subgroup (UL n w), IsOpen (U : Set (UL n w)) → FiniteDimensional ℂ (fixed (σ i w).ρ U)
  all : ∀ π₀, IsAutRepU π₀ → (∀ v, HasWeightAt π₀ v.embedding (lam v)) → HasLevel S π₀ K' →
    ∃ i, ∀ w ∈ S, IsCompU π₀ w (σ i w)
  tf : ∀ f, IsTest (KL n) K' f → (∃ w ∈ S, ∀ y, f w y ≠ 0 → y.1.val.charpoly.Separable) →
    ∑ i, ∏ᶠ w ∈ S, twTr (σ i w).ρ (KL n w) (K' w) (f w) LinearMap.id = geomU S lam f
attribute [instance] UFam.ft
structure UMod {S : Set (Pl E)} {lam : InfinitePlace E → DomWeight n} {K' : ∀ w : Pl E, Subgroup (UL n w)}
    (F : UFam S lam K') (B : Finset (Pl E)) (g : ∀ w : Pl E, UL n w → ℂ) where
  d : ℕ
  blk : Fin d → F.ι
  u : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)
  comm : ∀ c, Commute u (diagOp blk c)
  tr : ∀ (k : ℕ) f, IsTest (KL n) K' f → (∀ i, ∀ w ∈ B, locOp (F.σ i w) (K' w) (f w) = locOp (F.σ i w) (K' w) (g w) ^ k) →
    ∑ i, ∏ᶠ w ∈ S, twTr (F.σ i w).ρ (KL n w) (K' w) (f w) LinearMap.id =
      LinearMap.trace ℂ _ ((u ^ k * diagOp blk fun i => ∏ᶠ w ∈ S \ ↑B, twTr (F.σ i w).ρ (KL n w) (KL n w) (f w) LinearMap.id :
        EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) : EuclideanSpace ℂ (Fin d) →ₗ[ℂ] EuclideanSpace ℂ (Fin d))
  eig : ∀ i₀, (∀ w ∈ B, ∃ y, y ≠ 0 ∧ locOp (F.σ i₀ w) (K' w) (g w) y = y) →
    ∃ v, v ≠ 0 ∧ u v = v ∧ ∀ c, diagOp blk c v = c i₀ • v
def LevelOff (S : Set (Pl E)) (B : Finset (Pl E)) (K' : ∀ w : Pl E, Subgroup (UL n w)) : Prop :=
  (↑B : Set (Pl E)) ⊆ S ∧ IsLevelFam (fun w : Pl E => MonoidHom.id (UL n w)) (KL n) K' ∧ ∀ w, w ∉ B → K' w = KL n w
abbrev UGen (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) : Type := ℂ ⊕ (Σ w : Pl E, UL n w → ℂ)
namespace UGen
def Ok (S : Set (Pl E)) (B : Finset (Pl E)) : UGen E n → Prop :=
  Sum.elim (fun _ => True) fun x => x.1 ∈ S ∧ x.1 ∉ B ∧ IsHecke (KL n x.1) x.2
def adj : UGen E n → UGen E n := Sum.map (starRingEnd ℂ) fun x => ⟨x.1, lstar x.2⟩
def p {S : Set (Pl E)} {lam : InfinitePlace E → DomWeight n} {K' : ∀ w : Pl E, Subgroup (UL n w)} (F : UFam S lam K')
    (x : UGen E n) (i : F.ι) : ℂ :=
  Sum.elim id (fun x : Σ w : Pl E, UL n w → ℂ => twTr (F.σ i x.1).ρ (KL n x.1) (KL n x.1) x.2 LinearMap.id) x
def sc (l : List (UGen E n)) : ℂ := (l.map (Sum.elim id fun _ => 1)).prod
def sph (l : List (UGen E n)) (w : Pl E) : UL n w → ℂ :=
  l.foldr (fun x f => Sum.elim (fun _ => f) (fun y : Σ w : Pl E, UL n w → ℂ => if h : y.1 = w then lconv (h ▸ y.2) f else f) x)
    ((KL n w : Set (UL n w)).indicator 1)
end UGen
def lone {w : Pl E} (K' : Subgroup (UL n w)) : UL n w → ℂ :=
  (K' : Set (UL n w)).indicator fun _ => ((K'.relIndex (KL n w) : ℕ) : ℂ)
def lpow {w : Pl E} (K' : Subgroup (UL n w)) (g : UL n w → ℂ) : ℕ → UL n w → ℂ
  | 0 => lone K'
  | k + 1 => lconv g (lpow K' g k)
def fam (B : Finset (Pl E)) (K' : ∀ w : Pl E, Subgroup (UL n w)) (g : ∀ w : Pl E, UL n w → ℂ) (k : ℕ) (l : List (UGen E n))
    (w : Pl E) : UL n w → ℂ := if w ∈ B then lpow (K' w) (g w) k else UGen.sph l w
namespace UMod
variable {S : Set (Pl E)} {lam : InfinitePlace E → DomWeight n} {K' : ∀ w : Pl E, Subgroup (UL n w)}
  {F : UFam S lam K'} {B : Finset (Pl E)} {g : ∀ w : Pl E, UL n w → ℂ} (R : UMod F B g)
def op (x : UGen E n) : EuclideanSpace ℂ (Fin R.d) →L[ℂ] EuclideanSpace ℂ (Fin R.d) := diagOp R.blk (x.p F)
end UMod
def UAdj : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], GlobalTheory.BCT.Unr E → ∀ (n : ℕ) (S : Set (Pl E))
  (lam : InfinitePlace E → DomWeight n) (K' : ∀ w : Pl E, Subgroup (UL n w)) (F : UFam S lam K') (B : Finset (Pl E))
  (g : ∀ w : Pl E, UL n w → ℂ) (R : UMod F B g), LevelOff S B K' → ∀ x : UGen E n, x.Ok S B →
    x.adj.Ok S B ∧ R.op x.adj = star (R.op x)
def UWord : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], GlobalTheory.BCT.Unr E → ∀ (n : ℕ) (S : Set (Pl E))
  (lam : InfinitePlace E → DomWeight n) (K' : ∀ w : Pl E, Subgroup (UL n w)) (F : UFam S lam K') (B : Finset (Pl E))
  (g : ∀ w : Pl E, UL n w → ℂ) (R : UMod F B g), LevelOff S B K' → (∀ w ∈ B, IsHecke (K' w) (g w)) →
  ∀ (k : ℕ) (l : List (UGen E n)), (∀ x ∈ l, x.Ok S B) → IsTest (KL n) K' (fam B K' g k l) ∧
    ((∃ w ∈ S, ∀ y, fam B K' g k l w y ≠ 0 → y.1.val.charpoly.Separable) →
      LinearMap.trace ℂ _ ((R.u ^ k * (l.map R.op).prod : EuclideanSpace ℂ (Fin R.d) →L[ℂ] EuclideanSpace ℂ (Fin R.d)) : EuclideanSpace ℂ (Fin R.d) →ₗ[ℂ] EuclideanSpace ℂ (Fin R.d)) =
        UGen.sc l * geomU S lam (fam B K' g k l))
def UAdjOf : Prop := DiagAlg → LocAlg → SphOne → CompUnit → SphStar → UAdj
def UWordOf : Prop := DiagAlg → LocAlg → SphOne → CompUnit → SphStar → UWord
end PositivityTheory.Rg.BcB.F.U
end


