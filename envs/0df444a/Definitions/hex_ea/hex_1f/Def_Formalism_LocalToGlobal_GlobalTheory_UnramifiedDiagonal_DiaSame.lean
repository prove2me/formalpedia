-- Prove2me | Definitions.hex_ea.hex_1f.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedDiagonal_DiaSame
-- name    : Formalism_LocalToGlobal_GlobalTheory_UnramifiedDiagonal_DiaSame
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T23:14:24.159659+00:00
-- url     : https://prove2.me/theorems/ea1faaa1-e2c6-5bfb-95c1-731b507ca776
-- title:
--   Dia Same
-- statement:
--   Definitions and structural lemmas for Dia Same, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/UnramifiedDiagonal/DiaSame.lean

import Definitions.hex_4c.hex_53.Def_Formalism_SharpRestriction_GlobalSchurBounds_LemmaBSecondBranchOfLength
import Definitions.hex_77.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_NaturalTranslateAdelicFunction
import Definitions.hex_de.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_Joint0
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
namespace Formalism.L2.GlobalTheoryTheory.UnramifiedDiagonal
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0 NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {D : D7} {u : D.what₂.Word}
def UpDiaSame0F (T : Forms0 D u) : Prop :=
  ∀ (v : (D.mem u).A.vT) (a : ((D.mem u).A.Fv v)ˣ) (k : ℤ), (k : (D.mem u).A.Fv v) = a →
    ∀ δ, IsDia T.cls0.lev (T.atT.eV v).1 (T.atT.eV v).2 k δ →
    ∀ (c : (D.mem u).C.cls 0) (γd : GL (Fin (D.R.N 0)) D.host.E),
      γd ∈ UJ (sigD D : D.host.E →+* D.host.E) (gramN D 0 (Nat.zero_le _)) →
    ∀ κd : T.cls0.lev.U,
      (T.cls0.y c * δ).1 = bc (inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) γd *
        (T.cls0.y ((D.fm u).dil 0 v a c)).1 * κd.1 →
    ∃ (σ : {x : (D.fm u).lv 0 v c // (D.fm u).fv 0 v c x = 1} ≃
        {x : (D.fm u).lv 0 v ((D.fm u).dil 0 v a c) // (D.fm u).fv 0 v ((D.fm u).dil 0 v a c) x = 1})
      (Mv : {x : (D.fm u).lv 0 v c // (D.fm u).fv 0 v c x = 1} →
        UPts (sigD D) (gramN D 0 (Nat.zero_le _)) (FiniteAdeleRing (𝓞 D.host.F) D.host.F))
      (Mv2 : {x : (D.fm u).lv 0 v ((D.fm u).dil 0 v a c) // (D.fm u).fv 0 v ((D.fm u).dil 0 v a c) x = 1} →
        UPts (sigD D) (gramN D 0 (Nat.zero_le _)) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)),
      (∀ x, IsUpMvF T v c x.1 (Mv x)) ∧ (∀ x, IsUpMvF T v _ x.1 (Mv2 x)) ∧
      ∀ x, (Mv2 (σ x)).1⁻¹ * κd.1 * (δ.1⁻¹ * (Mv x).1 * δ.1) ∈ T.cls0.lev.U
def DnDiaSame0F (T : Forms0 D u) : Prop :=
  ∀ (v : (D.mem u).A.vT) (a : ((D.mem u).A.Fv v)ˣ) (k : ℤ), (k : (D.mem u).A.Fv v) = a →
    ∀ δ, IsDia T.cls0.lev (T.atT.eV v).1 (T.atT.eV v).2 k δ →
    ∀ (c : (D.mem u).C.cls 0) (γd : GL (Fin (D.R.N 0)) D.host.E),
      γd ∈ UJ (sigD D : D.host.E →+* D.host.E) (gramN D 0 (Nat.zero_le _)) →
    ∀ κd : T.cls0.lev.U,
      (T.cls0.y c * δ).1 = bc (inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) γd *
        (T.cls0.y ((D.fm u).dil 0 v a c)).1 * κd.1 →
    ∃ (σ : {x : Module.Dual ((D.mem u).A.Fv v) ((D.fm u).lk 0 v c) // x ((D.fm u).te 0 v c) = 1} ≃
        {x : Module.Dual ((D.mem u).A.Fv v) ((D.fm u).lk 0 v ((D.fm u).dil 0 v a c)) //
          x ((D.fm u).te 0 v ((D.fm u).dil 0 v a c)) = 1})
      (Mv : {x : Module.Dual ((D.mem u).A.Fv v) ((D.fm u).lk 0 v c) // x ((D.fm u).te 0 v c) = 1} →
        UPts (sigD D) (gramN D 0 (Nat.zero_le _)) (FiniteAdeleRing (𝓞 D.host.F) D.host.F))
      (Mv2 : {x : Module.Dual ((D.mem u).A.Fv v) ((D.fm u).lk 0 v ((D.fm u).dil 0 v a c)) //
          x ((D.fm u).te 0 v ((D.fm u).dil 0 v a c)) = 1} →
        UPts (sigD D) (gramN D 0 (Nat.zero_le _)) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)),
      (∀ x, IsDnMvF T v c x.1 (Mv x)) ∧ (∀ x, IsDnMvF T v _ x.1 (Mv2 x)) ∧
      ∀ x, (Mv2 (σ x)).1⁻¹ * κd.1 * (δ.1⁻¹ * (Mv x).1 * δ.1) ∈ T.cls0.lev.U
end Formalism.L2.GlobalTheoryTheory.UnramifiedDiagonal
end


