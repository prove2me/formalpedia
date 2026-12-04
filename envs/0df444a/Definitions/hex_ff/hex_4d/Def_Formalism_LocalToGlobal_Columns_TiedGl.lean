-- Prove2me | Definitions.hex_ff.hex_4d.Def_Formalism_LocalToGlobal_Columns_TiedGl
-- name    : Formalism_LocalToGlobal_Columns_TiedGl
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T02:46:16.199977+00:00
-- url     : https://prove2.me/theorems/ff4d7ef3-b726-595f-8223-b40df2bdfd10
-- title:
--   Tied Gl
-- statement:
--   Definitions and structural lemmas for Tied Gl, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedGl.lean

import Definitions.hex_e8.hex_3f.Def_Formalism_LocalToGlobal_Columns_TiedGlPl
import Definitions.hex_fd.hex_55.Def_Formalism_LocalToGlobal_Columns_TiedGlLev
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d8.hex_29.Thm_Formalism_L2_Col_glmPsi_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.UG Formalism.UG.P Formalism.L2.DIV
open Formalism.L2.Forms (kv redM InJ)
section Prod
variable {X : Fields} {Pr : Primes X} (hc : Formalism.BasicNotions.CMData X.F X.E) (hPr : Pr.Ok)
include hc hPr in
theorem glk_under_mem (i : Fin 2) {w : Pl X.E} (hw : w ∈ Pr.vG i) : (Pr.g i : 𝓞 X.F) ∈ (underPl X.F w).asIdeal :=
  (glk_under hc hPr i _).1 ⟨w, hw, rfl⟩
end Prod
section GLc
variable {X : Fields} {Pr : Primes X} {hc : Formalism.BasicNotions.CMData X.F X.E} (hPr : Pr.Ok) (S : GSplit (Pr := Pr) hc) {m : ℕ}
  (Ch : Chars X Pr m) (σ₀ : X.K →+* ℂ)
def tieGLoc (hCh : Ch.Ok) : Formalism.L2.Forms.GLoc X.F X.E hc.sig Pr.g where
  sp := S.sp
  sp_sig := S.sp_sig
  sp_alg := S.sp_alg
  piG := Pr.piG
  piG_norm i := by
    have := congrArg (algebraMap (𝓞 X.E) X.E) (hPr.piG_norm i)
    rw [map_mul, map_natCast] at this
    exact this
  sp_pi := S.sp_pi
  psi0 i v h := glmPsi (S.eK hPr i v h) σ₀ (Ch.psi0 (gwOf hc hPr i v h))
  psi_zero_nontrivial_character i v h := by
    intro h1
    apply hCh.psi_zero_nontrivial_character (gwOf hc hPr i v h)
    ext x
    have h2 := DFunLike.congr_fun h1 (S.eK hPr i v h x)
    rw [glmPsi_apply, AddChar.one_apply] at h2
    rw [AddChar.one_apply]
    exact σ₀.injective (h2.trans (map_one σ₀).symm)
  chiB i v h s := glmChi (S.eK hPr i v h) σ₀ (extChi (fun s => Ch.chi s (gwOf hc hPr i v h)) s)
end GLc
end Formalism.L2.Col


