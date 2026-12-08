-- Prove2me | Definitions.hex_97.hex_c1.Def_Formalism_LocalToGlobal_Columns_TiedValNorm
-- name    : Formalism_LocalToGlobal_Columns_TiedValNorm
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-08T04:10:51.455607+00:00
-- url     : https://prove2.me/theorems/97c1efc4-0058-5ead-ac42-8e7b395f3efc
-- title:
--   Tied Val Norm
-- statement:
--   Definitions and structural lemmas for Tied Val Norm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedValNorm.lean

import Definitions.hex_56.hex_9d.Def_Formalism_LocalToGlobal_Columns_TiedVal
import Definitions.hex_fa.hex_84.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkMapInitMinor
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_23.hex_af.Thm_Formalism_L2_Col_BasePi_mem
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt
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
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Poly
variable {ι : Type} [Fintype ι] {n : ℕ}
end Poly
section Pair
variable {E K : Type} [Field E] [Field K] [StarRing K] {ι : Type} [Fintype ι] {n : ℕ}
end Pair
section Round
variable {X : Fields} {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))}
  (lam : X.Tau → DomWeight n) (L : DecoSet X.E n ST SG → Submodule (𝓞 X.E) (Sp X.E n)) (Λ : LevFam X.E X.K n SG)
end Round
section Gen
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Λ : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs)
  (hX : X.Ok) (σ₀ : X.K →+* ℂ) (hσ : ∀ x : X.K, σ₀ (star x) = starRingEnd ℂ (σ₀ x)) (u : Pr.Word) (i : ℕ)
def Val.Norm (Q : ValCrd W Λ σ₀ u i) : Prop :=
  ∀ (s : X.K →+* ℂ) (x : (stepGSD W Λ u i).EqFun)
    (Pc : StCl W Λ u i → MvPolynomial (X.Tau × Fin (R.N i) × Fin (R.N i)) X.K),
    (∀ c z, (stepEv W Λ σ₀ hσ u i).emb x c z =
      fnOf _ (shiftOf Q.lt) 1 (MvPolynomial.map σ₀ (Pc c)) (valEY W Λ σ₀ u i Q z)) →
    ∀ o : Frames (gramC Q.J (embAt s X.emb)), o.IsON →
      (majAt (stepH (W := W) (Λ := Λ) hX u i).b (stepH (W := W) (Λ := Λ) hX u i).X (InfinitePlace.mk s) x x).re =
        (letI := (stepOk W Λ hX u i).fintypeCl
         ∑ c : StCl W Λ u i, (((Nat.card (StStab W Λ u i c) : ℕ) : ℂ)⁻¹).re * (∏ τ, ‖(o.1 τ).det‖ ^ (2 * shiftOf Q.lt τ)) *
          (nfAll (W.lamN u i) (subP o.1 (MvPolynomial.map s (Pc c))) (subP o.1 (MvPolynomial.map s (Pc c)))).re)
end Gen
section Rec
variable {d : ColDat} (a : ColArgs d) (hS : SpStd d.toColBase) (hH : HostHyp d) (hP : PtSurj d) (u : d.what₂.Word) (i : ℕ)
  (hi : i ≤ d.R.m) (eV : ((d.colRec a).mem u).A.vT ≃ CF.PlT (d.colRec a) u)
end Rec
end Formalism.L2.Col


