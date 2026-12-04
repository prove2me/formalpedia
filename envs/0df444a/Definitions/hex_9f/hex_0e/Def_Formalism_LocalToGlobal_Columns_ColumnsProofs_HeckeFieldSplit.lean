-- Prove2me | Definitions.hex_9f.hex_0e.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HeckeFieldSplit
-- name    : Formalism_LocalToGlobal_Columns_ColumnsProofs_HeckeFieldSplit
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T02:52:05.116473+00:00
-- url     : https://prove2.me/theorems/9f0e28c6-384c-5cf6-9910-52aa3bd0d04d
-- title:
--   Hecke Field Split
-- statement:
--   Definitions and structural lemmas for Hecke Field Split, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/HeckeFieldSplit.lean

import Mathlib
import Definitions.hex_f3.hex_89.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HFSCoef
import Definitions.hex_98.hex_f3.Def_Formalism_LocalToGlobal_Columns_PathCountSymmetricHolds
import Definitions.hex_f1.hex_f0.Def_Formalism_LocalToGlobal_Divisibility_LiftLatInst
import Theorems.hex_d4.hex_4c.Thm_Formalism_L2_Col_LevFam_coefMap_chr
import Theorems.hex_90.hex_51.Thm_Formalism_L2_Col_hfsJ_li
import Theorems.hex_6f.hex_dc.Thm_Formalism_L2_Col_hfsJ_smul
import Theorems.hex_65.hex_94.Thm_Formalism_L2_Col_hfsJ_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
section FormBC
variable {X : Fields} {L : Type} [Field L] [NumberField L] [StarRing L] (ι : X.K →+* L) {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))}
def hfsFormBC (F : CoefFrame ι) (C : CoefPk X n (DecoSet X.E n ST SG))
    (rho' : UF X.E n →* Module.End L (VV L C.lam)) (pair' : VV L C.lam →ₗ⋆[L] VV L C.lam →ₗ[L] L)
    (Nab' Del' : DecoSet X.E n ST SG → Submodule (𝓞 L) (VV L C.lam))
    (hrho : ∀ γ v, rho' γ (hfsJ ι C.lam v) = hfsJ ι C.lam (C.rho γ v)) (Λ : LevFam X.E X.K n SG) :
    GSDBC ι (formGSD C Λ) (formGSD (X := X.coefExt L ι) ⟨C.lam, rho', pair', Nab', Del'⟩ (Λ.coefMap ι)) where
  eG := MonoidHom.id _
  eG_surj g := ⟨g, rfl⟩
  eD := Equiv.refl _
  eD_smul _ _ := rfl
  j := hfsJ ι C.lam
  j_smul := hfsJ_smul ι C.lam
  li := hfsJ_li ι C.lam F
  sp := hfsJ_span ι C.lam F
  rho g v := by
    show (((Λ.coefMap ι).chr g.2 : Lˣ) : L) • rho' g.1 (hfsJ ι C.lam v) =
      hfsJ ι C.lam ((((Λ.chr g.2 : X.Kˣ)) : X.K) • C.rho g.1 v)
    have hc : (((Λ.coefMap ι).chr g.2 : Lˣ) : L) = ι (((Λ.chr g.2 : X.Kˣ)) : X.K) :=
      congrArg Units.val (LevFam.coefMap_chr ι Λ g.2)
    rw [hfsJ_smul, hrho, hc]
end FormBC
section Rows
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  {L : Type} [Field L] [NumberField L] [StarRing L] (ι : X.K →+* L)
end Rows
section Fam
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
end Fam
end Formalism.L2.Col


