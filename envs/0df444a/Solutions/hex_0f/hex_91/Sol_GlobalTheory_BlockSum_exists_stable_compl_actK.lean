-- Prove2me | solution 1 for GlobalTheory.BlockSum.exists_stable_compl_actK
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:19:10.164142+00:00
-- url     : https://prove2.me/submissions/f6d3960f-6329-41cf-87ae-7549c9766905

import Theorems.hex_84.hex_b7.Thm_GlobalTheory_BlockSum_exists_stable_compl
import Theorems.hex_81.hex_8b.Thm_Formalism_MainNotions_N_semisimple_family_of
import Mathlib
import Definitions.hex_04.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanLStable
import Definitions.hex_c9.hex_6d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocE
import Definitions.hex_c5.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitOfClosure
import Definitions.hex_f3.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PotentiallyCrystallineModuleEqCrystallineRestricStatement
import Definitions.hex_07.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ComplementedSup
import Definitions.hex_4e.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsStableComplActK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass Formalism.MainNotions.PairedCharacterCondition GlobalTheory.Pass.LocDual GlobalTheory.Pass.LocDual.OneX
open GlobalTheory GlobalTheory.BlockSum
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory.BlockSum
private theorem more1654_twist_has_compl {O K Γ : Type} [CommRing O] [Field K]
    [Group Γ] {n : ℕ} (f : O →+* K) (M : Γ →* Matrix (Fin n) (Fin n) O)
    (χ : Γ →* Oˣ) (hSS : IsSS (matRep (mapM f M)))
    (S : Submodule K (Fin n → K))
    (hS : ∀ g, ∀ y ∈ S, (mapM f (twistM M χ) g).mulVec y ∈ S) :
    ∃ C : Submodule K (Fin n → K),
      (∀ g, ∀ y ∈ C, (mapM f (twistM M χ) g).mulVec y ∈ C) ∧ IsCompl S C := by
  have hm (g : Γ) : mapM f (twistM M χ) g = f (χ g : O) • mapM f M g := by
    ext i j
    exact f.map_mul _ _
  have hs : Stable (matRep (mapM f M)) S := by
    intro g y hy
    change (mapM f M g).mulVec y ∈ S
    have h := S.smul_mem (f (((χ g)⁻¹ : Oˣ) : O)) (hS g y hy)
    rw [hm, Matrix.smul_mulVec, smul_smul, ← map_mul] at h
    simpa using h
  obtain ⟨C, hC, hSC⟩ := hSS S hs
  refine ⟨C, ?_, hSC⟩
  intro g y hy
  rw [hm, Matrix.smul_mulVec]
  exact C.smul_mem _ (hC g y hy)

theorem solution : ∀ (D : D7) (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
    (Xs : Set (D.nd.X i)), GoodR D.nd i r → ∀ {a : ℕ} (x : Fin a → ↥Xs)
    (W : Submodule (KK D.nd i) (Fin a → Fin D.R.nV → KK D.nd i)),
    (∀ γ : GE D.nd, ∀ v ∈ W, actK i r Xs x γ v ∈ W) →
    ∃ C : Submodule (KK D.nd i) (Fin a → Fin D.R.nV → KK D.nd i),
    (∀ γ : GE D.nd, ∀ v ∈ C, actK i r Xs x γ v ∈ C) ∧ IsCompl W C := by
  intro D i r Xs hr a x W hW
  classical
  let ρ : GE D.nd → Fin a → Matrix (Fin D.R.nV) (Fin D.R.nV) (KK D.nd i) :=
    fun γ b => mapM (toK D.nd i) (rTwO D.nd i r (x b)) γ
  have hblk : ∀ b, BlockHasCompl ρ b := by
    intro b S hS
    exact more1654_twist_has_compl (toK D.nd i) (rO D.nd i r (x b))
      (chiU D.nd i 1)⁻¹ ((Formalism.MainNotions.N.semisimple_family_of D i r hr) (x b).val) S hS
  obtain ⟨C, hC, hWC⟩ := exists_stable_compl ρ hblk W hW
  exact ⟨C, hC, hWC⟩
