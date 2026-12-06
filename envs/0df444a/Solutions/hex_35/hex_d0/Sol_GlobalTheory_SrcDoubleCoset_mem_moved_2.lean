-- Prove2me | solution 2 for GlobalTheory.SrcDoubleCoset.mem_moved
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T22:22:46.094039+00:00
-- url     : https://prove2.me/submissions/58f1510a-aa92-4255-b9a1-d7c838f982dd

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsMoveRight
import Definitions.hex_71.hex_39.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocalUnfoldingNonvanishingIffEventuallyNonzero
import Definitions.hex_09.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotMemVGsOfMemQE
import Definitions.hex_b2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevQFiniteIndexAndRoot
import Definitions.hex_5c.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnfoldedDatumNeZeroIffDoubleCoset
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Classical GlobalTheory.QNormal GlobalTheory.UnfoldLaw
noncomputable section
open GlobalTheory GlobalTheory.SrcDoubleCoset
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)}
namespace GlobalTheory.SrcDoubleCoset
theorem _root_.solution {i : ℕ} {P : HeightOneSpectrum (𝓞 X.E)} {h : AutY X R (i + 1)}
    (hh : h ∈ stabL X.E _ (lamYat (Pr := Pr) (R := R) (i + 1) P)) (z : HomE X.E (R.N i + cOf R i) (R.N (i + 1) + cOf R (i + 1))) :
    z ∈ movedHom (lamYat (Pr := Pr) (R := R) i P) (lamYat (Pr := Pr) (R := R) (i + 1) P) (1 : AutY X R i) h ↔
      ∀ v ∈ lamYat (Pr := Pr) (R := R) i P, z v ∈ lamYat (Pr := Pr) (R := R) (i + 1) P := by
  constructor
  · intro hz v hv
    have h1 : h.symm (z v) ∈ lamYat (Pr := Pr) (R := R) (i + 1) P := hz v hv
    have h2 := (hh (h.symm (z v))).2 h1
    rwa [LinearEquiv.apply_symm_apply] at h2
  · intro hz v hv
    show h.symm (z v) ∈ _
    exact (inv_mem hh (z v)).2 (hz v hv)
end GlobalTheory.SrcDoubleCoset
