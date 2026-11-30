-- Prove2me | Definitions.hex_34.hex_6b.Def_Formalism_LocalToGlobal_HermitianColumns_TiedCh
-- name    : Formalism_LocalToGlobal_HermitianColumns_TiedCh
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T15:34:57.834759+00:00
-- url     : https://prove2.me/theorems/346b6bc0-7806-5e25-90d6-fb0919e0c4a6
-- title:
--   Tied Ch
-- statement:
--   Definitions and structural lemmas for Tied Ch, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianColumns/TiedCh.lean

import Definitions.hex_fd.hex_71.Def_Formalism_LocalToGlobal_HermitianColumns_HermCols
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
namespace Formalism.L2.Herm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
structure HermColsCh (D : D7) where

  lev0 : LevelData D

  Ch : D.what₂.Word → ℕ → Type
  [ChFin : ∀ u i, Finite (Ch u i)]

  Ch_m : ∀ u, Nonempty (Unique (Ch u D.R.m))

  chOf : ∀ u i, (D.mem u).C.cls i → Ch u i

  lev : ∀ (u : D.what₂.Word) (i : ℕ), 1 ≤ i → i ≤ D.R.m → Ch u i →
    StepLevel D.sp.cm (D.sp.X i) D.host.g (D.mem u).A.T D.R.f

  cls : ∀ (u : D.what₂.Word) (i : ℕ) (h1 : 1 ≤ i) (hm : i ≤ D.R.m) (β : Ch u i),
    ClassTie D.sp.cm (D.sp.X i) (lev u i h1 hm β).Lb (lev u i h1 hm β).U
      (fun c : {c // chOf u i c = β} => (D.mem u).C.stab i c.1) (fun c => D.clsLat u i c.1)

  vT : ∀ u : D.what₂.Word, (D.mem u).A.vT ≃
    {v : HeightOneSpectrum (𝓞 D.host.F) // (((D.mem u).A.T : ℕ) : 𝓞 D.host.F) ∈ v.asIdeal}

  Fv : ∀ (u : D.what₂.Word) (v : (D.mem u).A.vT), (D.mem u).A.Fv v ≃+* (𝓞 D.host.F ⧸ (vT u v).1.asIdeal)
attribute [instance] HermColsCh.ChFin
end Formalism.L2.Herm
end


