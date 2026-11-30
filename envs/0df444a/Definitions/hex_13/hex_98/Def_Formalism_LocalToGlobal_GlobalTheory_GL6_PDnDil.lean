-- Prove2me | Definitions.hex_13.hex_98.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PDnDil
-- name    : Formalism_LocalToGlobal_GlobalTheory_GL6_PDnDil
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T11:05:10.350544+00:00
-- url     : https://prove2.me/theorems/13982e70-e126-52ba-b75a-6a0c040d11c4
-- title:
--   PDn Dil
-- statement:
--   Definitions and structural lemmas for PDn Dil, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PDnDil.lean

import Definitions.hex_d3.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_FrobeniusNoKernelOfHeckeRamified
import Definitions.hex_6d.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRLocV
import Theorems.hex_92.hex_63.Thm_Formalism_L2_Forms_FormsTied_dn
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
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
section DdlGen
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n : ℕ} {σ : E →ₐ[F] E} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
end DdlGen
section DdlLoc
variable {E : Type} [Field E] [NumberField E]
variable {E : Type} [Field E] [NumberField E]
end DdlLoc
section DdlTied
variable {D : D7} {u : D.what₂.Word}
def ddlW (Tf : FormsTied D u) (i : ℕ) (hi : i ≤ D.R.m) (v : (D.mem u).A.vT) (c1 c2 : (D.mem u).C.cls i)
    (g : GL (Fin (D.R.N i)) D.host.E) :
    GL (Fin (D.R.N i)) (D.host.E ⊗[D.host.F] (Tf.atT.eV v).1.adicCompletion D.host.F) :=
  bc (prV (E := D.host.E) (Tf.atT.eV v).1) (((Tf.cls i hi).y c1).1⁻¹ *
    bc (inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) g * ((Tf.cls i hi).y c2).1)
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2000000 in

def DnDilLocV (Tf : FormsTied D u) : Prop :=
  ∀ i (hi : i ≤ D.R.m) v c (g : Module.Dual ((D.mem u).A.Fv v) ((D.fm u).lk i v c)) (a : ((D.mem u).A.Fv v)ˣ) (k : ℤ),
    (k : (D.mem u).A.Fv v) = a → g ≠ 0 →
    ∀ (γ : UJ (sigD D : D.host.E →+* D.host.E) (gramN D i hi))
      (η : UPts (sigD D) (gramN D i hi) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) (κ : (Tf.cls i hi).lev.U),
      (∀ v', v' ≠ (Tf.atT.eV v).1 → bc (prV (E := D.host.E) v') η.1 = 1) →
      bc (inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) γ.1 *
        ((Tf.cls i hi).y ((D.fm u).dn i v c g)).1 = ((Tf.cls i hi).y c).1 * η.1 * κ.1 →
      Formalism.HermitianLatticesTheory.localization₂ (Tf.atT.Pv v) (mulLat γ.1.1 (Ld D u i hi ((D.fm u).dn i v c g))) =
        Formalism.HermitianLatticesTheory.localization₂ (Tf.atT.Pv v) (clsCrd D u i hi c) →
      (∀ (x : ↥(Ld D u i hi ((D.fm u).dn i v c g))) (hx : γ.1.1 *ᵥ x.1 ∈ Lk Tf.atT i hi v c),
        (D.fm u).fv i v _ ((Tf.lv i hi).pr v _ x) = g ((Tf.lv i hi).prk v c ⟨_, hx⟩)) →
    ∀ (γ' : UJ (sigD D : D.host.E →+* D.host.E) (gramN D i hi))
      (η' : UPts (sigD D) (gramN D i hi) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) (κ' : (Tf.cls i hi).lev.U),
      (∀ v', v' ≠ (Tf.atT.eV v).1 → bc (prV (E := D.host.E) v') η'.1 = 1) →
      bc (inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) γ'.1 *
        ((Tf.cls i hi).y ((D.fm u).dn i v c ((a : (D.mem u).A.Fv v) • g))).1 = ((Tf.cls i hi).y c).1 * η'.1 * κ'.1 →
      Formalism.HermitianLatticesTheory.localization₂ (Tf.atT.Pv v) (mulLat γ'.1.1 (Ld D u i hi ((D.fm u).dn i v c ((a : (D.mem u).A.Fv v) • g)))) =
        Formalism.HermitianLatticesTheory.localization₂ (Tf.atT.Pv v) (clsCrd D u i hi c) →
      (∀ (x : ↥(Ld D u i hi ((D.fm u).dn i v c ((a : (D.mem u).A.Fv v) • g)))) (hx : γ'.1.1 *ᵥ x.1 ∈ Lk Tf.atT i hi v c),
        (D.fm u).fv i v _ ((Tf.lv i hi).pr v _ x) = ((a : (D.mem u).A.Fv v) • g) ((Tf.lv i hi).prk v c ⟨_, hx⟩)) →
    Formalism.HermitianLatticesTheory.localization₂ (Tf.atT.Pv v) (mulLat (γ.1⁻¹ * γ'.1).1 (clsCrd D u i hi ((D.fm u).dn i v c ((a : (D.mem u).A.Fv v) • g)))) =
              Formalism.HermitianLatticesTheory.localization₂ (Tf.atT.Pv v) (clsCrd D u i hi ((D.fm u).dn i v c g)) ∧
    Formalism.HermitianLatticesTheory.localization₂ (rlvQ Tf.atT v) (mulLat (γ.1⁻¹ * γ'.1).1 (clsCrd D u i hi ((D.fm u).dn i v c ((a : (D.mem u).A.Fv v) • g)))) =
              Formalism.HermitianLatticesTheory.localization₂ (rlvQ Tf.atT v) (clsCrd D u i hi ((D.fm u).dn i v c g)) ∧
    ∃ hg : ddlW Tf i hi v ((D.fm u).dn i v c g) ((D.fm u).dn i v c ((a : (D.mem u).A.Fv v) • g)) (γ.1⁻¹ * γ'.1) ∈
        stabGL (latS (F := D.host.F) ((Tf.atT.eV v).1.adicCompletion D.host.F) (intV D.host.E (Tf.atT.eV v).1)
          (Submodule.span (𝓞 D.host.E) (dualSet (sigD D : D.host.E →+* D.host.E) (gramN D i hi) (Tf.cls i hi).lev.Lb))),
      ∀ x : latS (F := D.host.F) ((Tf.atT.eV v).1.adicCompletion D.host.F) (intV D.host.E (Tf.atT.eV v).1)
          (Submodule.span (𝓞 D.host.E) (dualSet (sigD D : D.host.E →+* D.host.E) (gramN D i hi) (Tf.cls i hi).lev.Lb)),
        k • (Tf.cls i hi).lev.fT (Tf.atT.eV v).1 (Tf.atT.eV v).2
            ⟨(ddlW Tf i hi v ((D.fm u).dn i v c g) ((D.fm u).dn i v c ((a : (D.mem u).A.Fv v) • g)) (γ.1⁻¹ * γ'.1)).1 *ᵥ x.1,
              (hg x.1).1 x.2⟩ =
          (Tf.cls i hi).lev.fT (Tf.atT.eV v).1 (Tf.atT.eV v).2 x
def LocalToGlobal₂ (Tf : FormsTied D u) : Prop :=
  ∀ i (hi : i ≤ D.R.m) v c, Lk Tf.atT i hi v c ≤ Ld D u i hi c ∧
    Formalism.HermitianLatticesTheory.localization₂ (Tf.atT.Pv v) (Lk Tf.atT i hi v c) ≤ Formalism.HermitianLatticesTheory.localization₂ (Tf.atT.Pv v) (clsCrd D u i hi c)
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2000000 in

def DnDilLocW (Tf : FormsTied D u) : Prop :=
  ∀ i (hi : i ≤ D.R.m) v c (g : Module.Dual ((D.mem u).A.Fv v) ((D.fm u).lk i v c)) (a : ((D.mem u).A.Fv v)ˣ) (k : ℤ),
    (k : (D.mem u).A.Fv v) = a → g ≠ 0 →
    ∀ (γ : UJ (sigD D : D.host.E →+* D.host.E) (gramN D i hi))
      (η : UPts (sigD D) (gramN D i hi) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) (κ : (Tf.cls i hi).lev.U),
      (∀ v', v' ≠ (Tf.atT.eV v).1 → bc (prV (E := D.host.E) v') η.1 = 1) →
      bc (inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) γ.1 *
        ((Tf.cls i hi).y ((D.fm u).dn i v c g)).1 = ((Tf.cls i hi).y c).1 * η.1 * κ.1 →
      Formalism.HermitianLatticesTheory.localization₂ (Tf.atT.Pv v) (mulLat γ.1.1 (Ld D u i hi ((D.fm u).dn i v c g))) =
        Formalism.HermitianLatticesTheory.localization₂ (Tf.atT.Pv v) (clsCrd D u i hi c) →
      (∀ (x : ↥(Ld D u i hi ((D.fm u).dn i v c g))) (hx : γ.1.1 *ᵥ x.1 ∈ Lk Tf.atT i hi v c),
        (D.fm u).fv i v _ ((Tf.lv i hi).pr v _ x) = g ((Tf.lv i hi).prk v c ⟨_, hx⟩)) →
    ∀ (γ' : UJ (sigD D : D.host.E →+* D.host.E) (gramN D i hi))
      (η' : UPts (sigD D) (gramN D i hi) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) (κ' : (Tf.cls i hi).lev.U),
      (∀ v', v' ≠ (Tf.atT.eV v).1 → bc (prV (E := D.host.E) v') η'.1 = 1) →
      bc (inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) γ'.1 *
        ((Tf.cls i hi).y ((D.fm u).dn i v c ((a : (D.mem u).A.Fv v) • g))).1 = ((Tf.cls i hi).y c).1 * η'.1 * κ'.1 →
      Formalism.HermitianLatticesTheory.localization₂ (Tf.atT.Pv v) (mulLat γ'.1.1 (Ld D u i hi ((D.fm u).dn i v c ((a : (D.mem u).A.Fv v) • g)))) =
        Formalism.HermitianLatticesTheory.localization₂ (Tf.atT.Pv v) (clsCrd D u i hi c) →
      (∀ (x : ↥(Ld D u i hi ((D.fm u).dn i v c ((a : (D.mem u).A.Fv v) • g)))) (hx : γ'.1.1 *ᵥ x.1 ∈ Lk Tf.atT i hi v c),
        (D.fm u).fv i v _ ((Tf.lv i hi).pr v _ x) = ((a : (D.mem u).A.Fv v) • g) ((Tf.lv i hi).prk v c ⟨_, hx⟩)) →
    Formalism.HermitianLatticesTheory.localization₂ (rlvQ Tf.atT v) (mulLat (γ.1⁻¹ * γ'.1).1 (clsCrd D u i hi ((D.fm u).dn i v c ((a : (D.mem u).A.Fv v) • g)))) =
              Formalism.HermitianLatticesTheory.localization₂ (rlvQ Tf.atT v) (clsCrd D u i hi ((D.fm u).dn i v c g)) ∧
    ∃ hg : ddlW Tf i hi v ((D.fm u).dn i v c g) ((D.fm u).dn i v c ((a : (D.mem u).A.Fv v) • g)) (γ.1⁻¹ * γ'.1) ∈
        stabGL (latS (F := D.host.F) ((Tf.atT.eV v).1.adicCompletion D.host.F) (intV D.host.E (Tf.atT.eV v).1)
          (Submodule.span (𝓞 D.host.E) (dualSet (sigD D : D.host.E →+* D.host.E) (gramN D i hi) (Tf.cls i hi).lev.Lb))),
      ∀ x : latS (F := D.host.F) ((Tf.atT.eV v).1.adicCompletion D.host.F) (intV D.host.E (Tf.atT.eV v).1)
          (Submodule.span (𝓞 D.host.E) (dualSet (sigD D : D.host.E →+* D.host.E) (gramN D i hi) (Tf.cls i hi).lev.Lb)),
        k • (Tf.cls i hi).lev.fT (Tf.atT.eV v).1 (Tf.atT.eV v).2
            ⟨(ddlW Tf i hi v ((D.fm u).dn i v c g) ((D.fm u).dn i v c ((a : (D.mem u).A.Fv v) • g)) (γ.1⁻¹ * γ'.1)).1 *ᵥ x.1,
              (hg x.1).1 x.2⟩ =
          (Tf.cls i hi).lev.fT (Tf.atT.eV v).1 (Tf.atT.eV v).2 x
end DdlTied
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases


