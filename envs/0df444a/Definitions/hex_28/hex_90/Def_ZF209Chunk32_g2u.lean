-- Prove2me | Definitions.hex_28.hex_90.Def_ZF209Chunk32_g2u
-- name    : ZF209Chunk32_g2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T07:57:46.001019+00:00
-- url     : https://prove2.me/theorems/28906202-2a88-5ab6-9437-34ddf345fa15
-- title:
--   ZF209Chunk32_g2u
-- statement:
--   ZF209Chunk32_g2u is a chunk in the ZF209 development, the 32_g2 successor importing only the published Def_ZF209Chunk31_g2u module. It develops ModelReplay, ModelNumericSetDefinitions, literal/bit membership and extensionality certificates, and lower induction certificates.

module

public import Definitions.hex_d3.hex_14.Def_ZF209Chunk31_g2u

set_option autoImplicit false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
@[expose] public section

section
/-! unit: ModelReplay1976 (from ProofSources/ModelReplay1976.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
-- Actual MMB 1975 powadd
theorem p1975 (a0 : M) (a1 : M) (a2 : M)  : (t10 (M := M) (t117 (M := M) (a0) (t44 (M := M) (a1) (a2))) (t45 (M := M) (t117 (M := M) (a0) (a1)) (t117 (M := M) (a0) (a2)))) := by
  let e0 (u0 : M) : Prop := (t10 (M := M) u0 (a2))
  let e1 (u0 : M) : M := (t44 (M := M) (a1) u0)
  let e2  : M := (t44 (M := M) (a1) (a2))
  let e3  : M := (t117 (M := M) (a0) (a1))
  let e4 (u0 : M) : M := (t117 (M := M) (a0) u0)
  let e5  : M := (t117 (M := M) (a0) (a2))
  let e6 (u0 : M) : M := (t117 (M := M) (a0) (e1 u0))
  let e7  : M := (t117 (M := M) (a0) (e2))
  let e8 (u0 : M) : M := (t45 (M := M) (e3) (e4 u0))
  let e9  : M := (t45 (M := M) (e3) (e5))
  let e10  : M := (t28 (M := M))
  let e11 (u0 : M) : Prop := (t10 (M := M) u0 (e10))
  let e12  : M := (t44 (M := M) (a1) (e10))
  let e13  : M := (t117 (M := M) (a0) (e10))
  let e14  : M := (t117 (M := M) (a0) (e12))
  let e15  : M := (t45 (M := M) (e3) (e13))
  let e16 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 u1)
  let e17 (u0 : M) : M := (t44 (M := M) (a1) u0)
  let e18 (u0 : M) : M := (t117 (M := M) (a0) u0)
  let e19 (u0 : M) : M := (t117 (M := M) (a0) (e17 u0))
  let e20 (u0 : M) : M := (t45 (M := M) (e3) (e18 u0))
  let e21 (u0 : M) : M := (t29 (M := M) u0)
  let e22 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 (e21 u1))
  let e23 (u0 : M) : M := (t44 (M := M) (a1) (e21 u0))
  let e24 (u0 : M) : M := (t117 (M := M) (a0) (e21 u0))
  let e25 (u0 : M) : M := (t117 (M := M) (a0) (e23 u0))
  let e26 (u0 : M) : M := (t45 (M := M) (e3) (e24 u0))
  let e32  : M := (t30 (M := M))
  let e38 (u0 : M) : M := (t29 (M := M) (e17 u0))
  let e39 (u0 : M) : Prop := (t10 (M := M) (e23 u0) (e38 u0))
  let e40 (u0 : M) : M := (t117 (M := M) (a0) (e38 u0))
  let e41 (u0 : M) : Prop := (t10 (M := M) (e25 u0) (e40 u0))
  let e42 (u0 : M) : M := (t45 (M := M) (e18 u0) (a0))
  let e43 (u0 : M) : Prop := (t10 (M := M) (e24 u0) (e42 u0))
  let e44 (u0 : M) : M := (t45 (M := M) (e3) (e42 u0))
  let e45 (u0 : M) : Prop := (t10 (M := M) (e26 u0) (e44 u0))
  let e46 (u0 : M) : Prop := (t10 (M := M) (e19 u0) (e20 u0))
  let e47 (u0 : M) : M := (t45 (M := M) (e19 u0) (a0))
  let e48 (u0 : M) : M := (t45 (M := M) (e20 u0) (a0))
  let e49 (u0 : M) : Prop := (t10 (M := M) (e6 u0) (e8 u0))
  let e51 (u0 : M) : Prop := (t10 (M := M) (e25 u0) (e26 u0))
  let ee : Nat → M := fun i => Nat.casesOn i a0 (fun i => Nat.casesOn i a1 (fun _ => t117 (M := M) a0 a1))
  let inputGraph : ZF209.MM0ModelPeano.FunctionGraphCertificate ee 1 (fun v => a1+v 0) := {
    formula := (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.Operator.Add.add.operator ![(Semiterm.fvar 1), (Semiterm.bvar 1)])])
    correct := by intro v y; rfl
  }
  let powGraph := literalPowerFunction_certificate ee 0
  let leftGraph := powGraph.compose (G := fun x => a1+x) inputGraph
  let multGraph : ZF209.MM0ModelPeano.FunctionGraphCertificate ee 1 (fun v => (t117 (M := M) a0 a1)*v 0) := {
    formula := (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.Operator.Mul.mul.operator ![(Semiterm.fvar 2), (Semiterm.bvar 1)])])
    correct := by intro v y; rfl
  }
  let rightGraph := multGraph.compose (F := fun x => (t117 (M := M) a0 a1)*x) (G := fun x => t117 (M := M) a0 x) powGraph
  let inductionCertificate : ZF209.MM0ModelPeano.FormulaCertificate ee 1 (fun v => e49 (v 0)) :=
    leftGraph.equal rightGraph
  have v0 := fun z0 : M => p8 (e0 z0)
  have v1 := fun z0 : M => p800 (M := M) (e0 z0) (a1) z0 (a2) (v0 z0)
  have v2 := fun z0 : M => p1963 (M := M) (e0 z0) (a0) (e1 z0) (e2) (v1 z0)
  have v3 := fun z0 : M => p1963 (M := M) (e0 z0) (a0) z0 (a2) (v0 z0)
  have v4 := fun z0 : M => p804 (M := M) (e0 z0) (e3) (e4 z0) (e5) (v3 z0)
  have v5 := fun z0 : M => p350 (M := M) (e0 z0) (e6 z0) (e7) (e8 z0) (e9) (v2 z0) (v4 z0)
  have v6 := fun z0 : M => p8 (e11 z0)
  have v7 := fun z0 : M => p800 (M := M) (e11 z0) (a1) z0 (e10) (v6 z0)
  have v8 := fun z0 : M => p1963 (M := M) (e11 z0) (a0) (e1 z0) (e12) (v7 z0)
  have v9 := fun z0 : M => p1963 (M := M) (e11 z0) (a0) z0 (e10) (v6 z0)
  have v10 := fun z0 : M => p804 (M := M) (e11 z0) (e3) (e4 z0) (e13) (v9 z0)
  have v11 := fun z0 : M => p350 (M := M) (e11 z0) (e6 z0) (e14) (e8 z0) (e15) (v8 z0) (v10 z0)
  have v12 := fun z0 : M => fun z1 : M => p8 (e16 z0 z1)
  have v13 := fun z0 : M => fun z1 : M => p800 (M := M) (e16 z0 z1) (a1) z0 z1 (v12 z0 z1)
  have v14 := fun z0 : M => fun z1 : M => p1963 (M := M) (e16 z0 z1) (a0) (e1 z0) (e17 z1) (v13 z0 z1)
  have v15 := fun z0 : M => fun z1 : M => p1963 (M := M) (e16 z0 z1) (a0) z0 z1 (v12 z0 z1)
  have v16 := fun z0 : M => fun z1 : M => p804 (M := M) (e16 z0 z1) (e3) (e4 z0) (e18 z1) (v15 z0 z1)
  have v17 := fun z0 : M => fun z1 : M => p350 (M := M) (e16 z0 z1) (e6 z0) (e19 z1) (e8 z0) (e20 z1) (v14 z0 z1) (v16 z0 z1)
  have v18 := fun z0 : M => fun z1 : M => p8 (e22 z0 z1)
  have v19 := fun z0 : M => fun z1 : M => p800 (M := M) (e22 z0 z1) (a1) z0 (e21 z1) (v18 z0 z1)
  have v20 := fun z0 : M => fun z1 : M => p1963 (M := M) (e22 z0 z1) (a0) (e1 z0) (e23 z1) (v19 z0 z1)
  have v21 := fun z0 : M => fun z1 : M => p1963 (M := M) (e22 z0 z1) (a0) z0 (e21 z1) (v18 z0 z1)
  have v22 := fun z0 : M => fun z1 : M => p804 (M := M) (e22 z0 z1) (e3) (e4 z0) (e24 z1) (v21 z0 z1)
  have v23 := fun z0 : M => fun z1 : M => p350 (M := M) (e22 z0 z1) (e6 z0) (e25 z1) (e8 z0) (e26 z1) (v20 z0 z1) (v22 z0 z1)
  have v24 := p344 (M := M) (e14) (e3) (e15)
  have v25 := p1964 (M := M) (a0) (e12) (a1)
  have v26 := b792 (M := M) (a1)
  have v27 := ((v25) (v26))
  have v28 := ((v24) (v27))
  have v29 := p342 (M := M) (e15) ((show M from (t45 (M := M) (e3) (e32)))) (e3)
  have v30 := p805 (M := M) (e3) (e13) (e32)
  have v31 := p1965 (M := M) (a0)
  have v32 := ((v30) (v31))
  have v33 := ((v29) (v32))
  have v34 := p828 (M := M) (e3)
  have v35 := ((v33) (v34))
  have v36 := ((v28) (v35))
  have v37 := fun z0 : M => p1964 (M := M) (a0) (e23 z0) (e38 z0)
  have v38 := fun z0 : M => b793 (M := M) (a1) z0
  have v39 := fun z0 : M => ((v37 z0) (v38 z0))
  have v40 := fun z0 : M => p805 (M := M) (e3) (e24 z0) (e42 z0)
  have v41 := fun z0 : M => p1967 (M := M) (a0) z0
  have v42 := fun z0 : M => ((v40 z0) (v41 z0))
  have v43 := fun z0 : M => p1967 (M := M) (a0) (e17 z0)
  have v44 := fun z0 : M => p834 (M := M) (e3) (e18 z0) (a0)
  have v45 := fun z0 : M => p803 (M := M) (e19 z0) (e20 z0) (a0)
  have v46 := fun z0 : M => p362 (M := M) (e46 z0) (e47 z0) (e48 z0) (e44 z0) (v44 z0) (v45 z0)
  have v47 := fun z0 : M => p360 (M := M) (e46 z0) (e40 z0) (e47 z0) (e44 z0) (v43 z0) (v46 z0)
  have v48 := fun z0 : M => p365 (M := M) (e46 z0) (e40 z0) (e44 z0) (e25 z0) (e26 z0) (v39 z0) (v42 z0) (v47 z0)
  have v49 := p741 (M := M) ee (fun w1 : M => (a2)) (fun w0 : M => (e49 w0)) (fun w1 : M => ((show Prop from (t10 (M := M) (e14) (e15))))) (fun w1 : M => ((show Prop from (t10 (M := M) (e7) (e9))))) (fun w1 : M => (e46 w1)) (fun w1 : M => (e51 w1)) inductionCertificate ((fun w0 : M => (fun w1 : M => v5 w0))) ((fun w0 : M => (fun w1 : M => v11 w0))) ((fun w0 : M => (fun w1 : M => v17 w0 w1))) ((fun w0 : M => (fun w1 : M => v23 w0 w1))) ((fun w1 : M => v36)) ((fun w1 : M => v48 w1)) 0
  exact v49
-- Actual MMB 1976 powmul

end ZF209.MM0ModelReplay
end

section
/-! unit: ModelReplay1999 (from ProofSources/ModelReplay1999.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
-- Actual MMB 1977 powdvd
theorem p1977 (a0 : M) (a1 : M) (a2 : M)  : (t0 (t47 (M := M) (a1) (a2)) (t58 (M := M) (t117 (M := M) (a0) (a1)) (t117 (M := M) (a0) (a2)))) := by
  let e0  : M := (t117 (M := M) (a0) (a1))
  let e1  : M := (t46 (M := M) (a2) (a1))
  let e2  : M := (t117 (M := M) (a0) (e1))
  let e3  : Prop := (t47 (M := M) (a1) (a2))
  let e4  : M := (t44 (M := M) (e1) (a1))
  let e5  : M := (t45 (M := M) (e2) (e0))
  let e7  : M := (t117 (M := M) (a0) (a2))
  have v0 := p1130 (M := M) (e0) (e2)
  have v1 := p1975 (M := M) (a0) (e1) (a1)
  have v2 := p861 (M := M) (a2) (a1)
  have v3 := p1963 (M := M) (e3) (a0) (e4) (a2) (v2)
  have v4 := p361 (M := M) (e3) (e5) ((show M from (t117 (M := M) (a0) (e4)))) (e7) (v1) (v3)
  have v5 := p1122 (M := M) (e3) (e0) (e5) (e7) (v4)
  have v6 := p121 (e3) ((show Prop from (t58 (M := M) (e0) (e5)))) ((show Prop from (t58 (M := M) (e0) (e7)))) (v0) (v5)
  exact v6
-- Actual MMB 1978 powdvd1
theorem p1978 (a0 : M) (a1 : M)  : (t0 (t48 (M := M) (t28 (M := M)) (a1)) (t58 (M := M) (a0) (t117 (M := M) (a0) (a1)))) := by
  let e1  : M := (t117 (M := M) (a0) ((show M from (t30 (M := M)))))
  let e2  : M := (t117 (M := M) (a0) (a1))
  let e4  : Prop := (t58 (M := M) (e1) (e2))
  let e7  : M := (t28 (M := M))
  let e9  : Prop := (t48 (M := M) (e7) (a1))
  let e10  : Prop := (t0 (e9) (e4))
  have v0 := p1121 (M := M) (e1) (a0) (e2)
  have v1 := p1968 (M := M) (a0)
  have v2 := ((v0) (v1))
  have v3 := p1977 (M := M) (a0) ((show M from (t29 (M := M) (e7)))) (a1)
  have v4 : (e10) := (show (e10) from v3)
  have v5 := p153 (e9) (e4) ((show Prop from (t58 (M := M) (a0) (e2)))) (v2) (v4)
  exact v5
-- Actual MMB 1979 lepow2a
theorem p1979 (a0 : M) (a1 : M) (a2 : M)  : (t0 (t13 (M := M) (a0) (t28 (M := M))) (t0 (t47 (M := M) (a1) (a2)) (t47 (M := M) (t117 (M := M) (a0) (a1)) (t117 (M := M) (a0) (a2))))) := by
  let e0  : M := (t28 (M := M))
  let e1  : Prop := (t13 (M := M) (a0) (e0))
  let e2  : Prop := (t47 (M := M) (a1) (a2))
  let e3  : M := (t117 (M := M) (a0) (a2))
  let e5  : M := (t117 (M := M) (a0) (a1))
  have v0 := p1972 (M := M) (a0) (a2)
  have v1 := p62 (e1) (e2) ((show Prop from (t13 (M := M) (e3) (e0)))) (v0)
  have v2 := p1977 (M := M) (a0) (a1) (a2)
  have v3 := p63 (e1) (e2) ((show Prop from (t58 (M := M) (e5) (e3)))) (v2)
  have v4 := p1139 (M := M) ((show Prop from (t2 (e1) (e2)))) (e5) (e3) (v1) (v3)
  have v5 := p84 (e1) (e2) ((show Prop from (t47 (M := M) (e5) (e3)))) (v4)
  exact v5
-- Actual MMB 1980 ltpow2
theorem p1982 (a0 : Prop) (a1 : M) (a2 : M) (a3 : M) (a4 : M) (h0 : (t0 (a0) (t10 (M := M) (a1) (a2)))) (h1 : (t0 (a0) (t10 (M := M) (a3) (a4)))) : (t0 (a0) (t10 (M := M) (t118 (M := M) (a1) (a3)) (t118 (M := M) (a2) (a4)))) := by
  let e0  : M := (t31 (M := M))
  let e6  : Prop := (t0 (a0) ((show Prop from (t10 (M := M) ((show M from (t118 (M := M) (a1) (a3)))) ((show M from (t118 (M := M) (a2) (a4))))))))
  have v0 := p1963 (M := M) (a0) (e0) (a3) (a4) (h1)
  have v1 := p797 (M := M) (a0) (a1) (a2) ((show M from (t117 (M := M) (e0) (a3)))) ((show M from (t117 (M := M) (e0) (a4)))) (h0) (v0)
  have v2 : (e6) := (show (e6) from v1)
  exact v2
-- Actual MMB 1983 shleq
theorem p1986 (a0 : Prop) (a1 : M) (a2 : M) (a3 : M) (h0 : (t0 (a0) (t10 (M := M) (a2) (a3)))) : (t0 (a0) (t10 (M := M) (t118 (M := M) (a1) (a2)) (t118 (M := M) (a1) (a3)))) := by
  have v0 := p354 (M := M) (a0) (a1)
  have v1 := p1982 (M := M) (a0) (a1) (a1) (a2) (a3) (v0) (h0)
  exact v1
-- Actual MMB 1987 shleq2
theorem p1988 (a0 : Prop) (a1 : M) (a2 : M) (a3 : M) (a4 : M) (h0 : (t0 (a0) (t10 (M := M) (a1) (a2)))) (h1 : (t0 (a0) (t10 (M := M) (a3) (a4)))) : (t0 (a0) (t10 (M := M) (t119 (M := M) (a1) (a3)) (t119 (M := M) (a2) (a4)))) := by
  let e0  : M := (t31 (M := M))
  let e6  : Prop := (t0 (a0) ((show Prop from (t10 (M := M) ((show M from (t119 (M := M) (a1) (a3)))) ((show M from (t119 (M := M) (a2) (a4))))))))
  have v0 := p1963 (M := M) (a0) (e0) (a3) (a4) (h1)
  have v1 := p1059 (M := M) (a0) (a1) (a2) ((show M from (t117 (M := M) (e0) (a3)))) ((show M from (t117 (M := M) (e0) (a4)))) (h0) (v0)
  have v2 : (e6) := (show (e6) from v1)
  exact v2
-- Actual MMB 1989 shreq
theorem p1990 (a0 : Prop) (a1 : M) (a2 : M) (a3 : M) (h0 : (t0 (a0) (t10 (M := M) (a1) (a2)))) : (t0 (a0) (t10 (M := M) (t119 (M := M) (a1) (a3)) (t119 (M := M) (a2) (a3)))) := by
  have v0 := p354 (M := M) (a0) (a3)
  have v1 := p1988 (M := M) (a0) (a1) (a2) (a3) (a3) (h0) (v0)
  exact v1
-- Actual MMB 1991 shreq1
theorem p1991 (a0 : M) (a1 : M) (a2 : M)  : (t0 (t10 (M := M) (a0) (a1)) (t10 (M := M) (t119 (M := M) (a0) (a2)) (t119 (M := M) (a1) (a2)))) := by
  let e0  : Prop := (t10 (M := M) (a0) (a1))
  have v0 := p8 (e0)
  have v1 := p1990 (M := M) (e0) (a0) (a1) (a2) (v0)
  exact v1
-- Actual MMB 1992 shreq2d
theorem p1992 (a0 : Prop) (a1 : M) (a2 : M) (a3 : M) (h0 : (t0 (a0) (t10 (M := M) (a2) (a3)))) : (t0 (a0) (t10 (M := M) (t119 (M := M) (a1) (a2)) (t119 (M := M) (a1) (a3)))) := by
  have v0 := p354 (M := M) (a0) (a1)
  have v1 := p1988 (M := M) (a0) (a1) (a1) (a2) (a3) (v0) (h0)
  exact v1
-- Actual MMB 1993 shreq2
theorem p1993 (a0 : M) (a1 : M) (a2 : M)  : (t0 (t10 (M := M) (a1) (a2)) (t10 (M := M) (t119 (M := M) (a0) (a1)) (t119 (M := M) (a0) (a2)))) := by
  let e0  : Prop := (t10 (M := M) (a1) (a2))
  have v0 := p8 (e0)
  have v1 := p1992 (M := M) (e0) (a0) (a1) (a2) (v0)
  exact v1
-- Actual MMB 1994 shl01
theorem p1996 (a0 : M)  : (t10 (M := M) (t118 (M := M) (t30 (M := M)) (a0)) (t117 (M := M) (t31 (M := M)) (a0))) := by
  let e1  : M := (t117 (M := M) ((show M from (t31 (M := M)))) (a0))
  let e4  : Prop := (t10 (M := M) ((show M from (t118 (M := M) ((show M from (t30 (M := M)))) (a0)))) (e1))
  have v0 := p829 (M := M) (e1)
  have v1 : (e4) := (show (e4) from v0)
  exact v1
-- Actual MMB 1997 shl12
theorem p1998 (a0 : M) (a1 : M) (a2 : M)  : (t10 (M := M) (t118 (M := M) (t118 (M := M) (a0) (a1)) (a2)) (t118 (M := M) (a0) (t44 (M := M) (a1) (a2)))) := by
  let e1  : M := (t118 (M := M) ((show M from (t118 (M := M) (a0) (a1)))) (a2))
  let e2  : M := (t31 (M := M))
  let e3  : M := (t117 (M := M) (e2) (a1))
  let e4  : M := (t117 (M := M) (e2) (a2))
  let e5  : M := (t45 (M := M) (e3) (e4))
  let e6  : M := (t45 (M := M) (a0) (e5))
  let e7  : M := (t44 (M := M) (a1) (a2))
  let e8  : M := (t118 (M := M) (a0) (e7))
  let e9  : Prop := (t10 (M := M) (e1) (e6))
  let e13  : M := (t117 (M := M) (e2) (e7))
  let e15  : Prop := (t0 ((show Prop from (t10 (M := M) (e13) (e5)))) ((show Prop from (t10 (M := M) (e8) (e6)))))
  have v0 := p344 (M := M) (e1) (e6) (e8)
  have v1 := p834 (M := M) (a0) (e3) (e4)
  have v2 : (e9) := (show (e9) from v1)
  have v3 := ((v0) (v2))
  have v4 := p805 (M := M) (a0) (e13) (e5)
  have v5 : (e15) := (show (e15) from v4)
  have v6 := p1975 (M := M) (e2) (a1) (a2)
  have v7 := ((v5) (v6))
  have v8 := ((v3) (v7))
  exact v8
-- Actual MMB 1999 shladd

end ZF209.MM0ModelReplay
end

section
/-! unit: ModelNumericSetDefinitions (from ProofSources/ModelNumericSetDefinitions.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable def t122 (a0 : M)  : M := (t117 (M := M) (t31 (M := M)) (a0))
noncomputable def t132 (a0 : M) (a1 : (M → Prop))  : M := (t121 (M := M) (t19 (M := M) (t120 (M := M) (a0)) (a1)))
noncomputable def t135 (a1 : M) (a2 : M → M)  : M := (t121 (M := M) (t81 (M := M) (t82 (M := M) (fun x2_0 : M => (a2 x2_0))) (t120 (M := M) (a1))))
noncomputable def t146 (a0 : (M → Prop))  : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (t145 (M := M) (a0) x0_0)))
noncomputable def t147 (a0 : M)  : M := (t142 (M := M) (t28 (M := M)) (t89 (M := M) (fun x1_0 : M => (t89 (M := M) (fun x2_0 : M => (t82 (M := M) (fun x3_0 : M => (t29 (M := M) x3_0))))))) (a0))
noncomputable def t149 (a0 : M) (a1 : M)  : M := (t142 (M := M) (a1) (t89 (M := M) (fun x1_0 : M => (t89 (M := M) (fun x2_0 : M => (t82 (M := M) (fun x3_0 : M => (t131 (M := M) x1_0 x3_0))))))) (a0))
noncomputable def t150 (a0 : M) (a1 : M)  : M := (t149 (M := M) (a0) (t131 (M := M) (a1) (t28 (M := M))))
noncomputable def t151 (a0 : M)  : M := (t142 (M := M) (t28 (M := M)) (t89 (M := M) (fun x1_0 : M => (t89 (M := M) (fun x2_0 : M => (t82 (M := M) (fun x3_0 : M => (t135 (M := M) (t124 (M := M) (t29 (M := M) (t125 (M := M) (t76 (M := M) (t120 (M := M) x3_0))))) (fun x4_0 : M => (t50 (M := M) (t10 (M := M) x4_0 (t28 (M := M))) x1_0 (t84 (M := M) (t120 (M := M) x3_0) (t46 (M := M) x4_0 (t30 (M := M))))))))))))) (a0))
noncomputable def t152 (a0 : M) (a1 : M)  : M := (t50 (M := M) (t48 (M := M) (a0) (t147 (M := M) (a1))) (t29 (M := M) (t84 (M := M) (t120 (M := M) (t151 (M := M) (a1))) (a0))) (t28 (M := M)))
noncomputable def t153 (a0 : M) (a1 : M)  : M := (t110 (M := M) (t28 (M := M)) (t82 (M := M) (fun x1_0 : M => (t131 (M := M) (a0) x1_0))) (a1))

end ZF209.MM0ModelReplay
end

section
/-! unit: ModelReplay2037 (from ProofSources/ModelReplay2037.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
-- Actual MMB 2000 shlpow2dvd
theorem p2000 (a0 : M) (a1 : M)  : (t58 (M := M) (t117 (M := M) (t31 (M := M)) (a1)) (t118 (M := M) (a0) (a1))) := by
  let e1  : M := (t117 (M := M) ((show M from (t31 (M := M)))) (a1))
  let e3  : Prop := (t58 (M := M) (e1) ((show M from (t118 (M := M) (a0) (a1)))))
  have v0 := p1130 (M := M) (e1) (a0)
  have v1 : (e3) := (show (e3) from v0)
  exact v1
-- Actual MMB 2001 shl2dvd
theorem p2001 (a0 : M) (a1 : M)  : (t0 (t48 (M := M) (t28 (M := M)) (a1)) (t58 (M := M) (t31 (M := M)) (t118 (M := M) (a0) (a1)))) := by
  let e0  : M := (t31 (M := M))
  let e1  : M := (t117 (M := M) (e0) (a1))
  let e2  : M := (t118 (M := M) (a0) (a1))
  let e3  : Prop := (t58 (M := M) (e0) (e1))
  let e5  : Prop := (t58 (M := M) (e0) (e2))
  have v0 := p1978 (M := M) (e0) (a1)
  have v1 := p2000 (M := M) (a0) (a1)
  have v2 := p1132 (M := M) (e0) (e1) (e2)
  have v3 := p7 (e3) ((show Prop from (t58 (M := M) (e1) (e2)))) (e5) (v1) (v2)
  have v4 := p11 ((show Prop from (t48 (M := M) ((show M from (t28 (M := M)))) (a1)))) (e3) (e5) (v0) (v3)
  exact v4
-- Actual MMB 2002 shr01
theorem p2003 (a0 : M)  : (t10 (M := M) (t119 (M := M) (a0) (t28 (M := M))) (a0)) := by
  let e0  : M := (t28 (M := M))
  let e1  : M := (t119 (M := M) (a0) (e0))
  let e2  : M := (t30 (M := M))
  let e3  : M := (t56 (M := M) (a0) (e2))
  let e4  : M := (t31 (M := M))
  let e5  : M := (t117 (M := M) (e4) (e0))
  let e8  : Prop := (t0 ((show Prop from (t10 (M := M) (e5) (e2)))) ((show Prop from (t10 (M := M) (e1) (e3)))))
  have v0 := p342 (M := M) (e1) (e3) (a0)
  have v1 := p1064 (M := M) (a0) (e5) (e2)
  have v2 : (e8) := (show (e8) from v1)
  have v3 := p1965 (M := M) (e4)
  have v4 := ((v2) (v3))
  have v5 := ((v0) (v4))
  have v6 := p1083 (M := M) (a0)
  have v7 := ((v5) (v6))
  exact v7
-- Actual MMB 2004 shr12
theorem p2004 (a0 : M)  : (t10 (M := M) (t119 (M := M) (a0) (t30 (M := M))) (t56 (M := M) (a0) (t31 (M := M)))) := by
  let e0  : M := (t31 (M := M))
  let e1  : M := (t30 (M := M))
  let e2  : M := (t117 (M := M) (e0) (e1))
  let e3  : Prop := (t10 (M := M) (e2) (e0))
  let e6  : Prop := (t10 (M := M) ((show M from (t119 (M := M) (a0) (e1)))) ((show M from (t56 (M := M) (a0) (e0)))))
  let e7  : Prop := (t0 (e3) (e6))
  have v0 := p1064 (M := M) (a0) (e2) (e0)
  have v1 : (e7) := (show (e7) from v0)
  have v2 := p1968 (M := M) (e0)
  have v3 := b3 (e3) (e6) (v1) (v2)
  exact v3
-- Actual MMB 2005 shrshr
theorem p2005 (a0 : M) (a1 : M) (a2 : M)  : (t10 (M := M) (t119 (M := M) (t119 (M := M) (a0) (a1)) (a2)) (t119 (M := M) (a0) (t44 (M := M) (a1) (a2)))) := by
  let e1  : M := (t119 (M := M) ((show M from (t119 (M := M) (a0) (a1)))) (a2))
  let e2  : M := (t31 (M := M))
  let e3  : M := (t117 (M := M) (e2) (a1))
  let e4  : M := (t117 (M := M) (e2) (a2))
  let e5  : M := (t45 (M := M) (e3) (e4))
  let e6  : M := (t56 (M := M) (a0) (e5))
  let e7  : M := (t44 (M := M) (a1) (a2))
  let e8  : M := (t119 (M := M) (a0) (e7))
  let e9  : Prop := (t10 (M := M) (e1) (e6))
  let e13  : M := (t117 (M := M) (e2) (e7))
  let e15  : Prop := (t0 ((show Prop from (t10 (M := M) (e13) (e5)))) ((show Prop from (t10 (M := M) (e8) (e6)))))
  have v0 := p344 (M := M) (e1) (e6) (e8)
  have v1 := p1110 (M := M) (a0) (e3) (e4)
  have v2 : (e9) := (show (e9) from v1)
  have v3 := ((v0) (v2))
  have v4 := p1064 (M := M) (a0) (e13) (e5)
  have v5 : (e15) := (show (e15) from v4)
  have v6 := p1975 (M := M) (e2) (a1) (a2)
  have v7 := ((v5) (v6))
  have v8 := ((v3) (v7))
  exact v8
-- Actual MMB 2006 shrmodadd1
theorem p2011 (a0 : M) (a1 : M)  : (t10 (M := M) (t119 (M := M) (t118 (M := M) (a0) (a1)) (a1)) (a0)) := by
  let e1  : M := (t117 (M := M) ((show M from (t31 (M := M)))) (a1))
  let e3  : Prop := (t13 (M := M) (e1) ((show M from (t28 (M := M)))))
  let e6  : Prop := (t10 (M := M) ((show M from (t119 (M := M) ((show M from (t118 (M := M) (a0) (a1)))) (a1)))) (a0))
  let e7  : Prop := (t0 (e3) (e6))
  have v0 := p1093 (M := M) (a0) (e1)
  have v1 : (e7) := (show (e7) from v0)
  have v2 := p1973 (M := M) (a1)
  have v3 := b3 (e3) (e6) (v1) (v2)
  exact v3
-- Actual MMB 2012 shrshl1
theorem p2012 (a0 : M) (a1 : M) (a2 : M)  : (t0 (t47 (M := M) (a2) (a1)) (t10 (M := M) (t119 (M := M) (t118 (M := M) (a0) (a1)) (a2)) (t118 (M := M) (a0) (t46 (M := M) (a1) (a2))))) := by
  let e0  : M := (t46 (M := M) (a1) (a2))
  let e1  : M := (t118 (M := M) (a0) (e0))
  let e2  : Prop := (t47 (M := M) (a2) (a1))
  let e3  : M := (t44 (M := M) (e0) (a2))
  let e4  : M := (t118 (M := M) (a0) (a1))
  let e6  : M := (t118 (M := M) (e1) (a2))
  have v0 := p2011 (M := M) (e1) (a2)
  have v1 := p1998 (M := M) (a0) (e0) (a2)
  have v2 := p861 (M := M) (a1) (a2)
  have v3 := p356 (M := M) (e2) (e3) (a1) (v2)
  have v4 := p1986 (M := M) (e2) (a0) (a1) (e3) (v3)
  have v5 := p363 (M := M) (e2) (e4) ((show M from (t118 (M := M) (a0) (e3)))) (e6) (v1) (v4)
  have v6 := p1990 (M := M) (e2) (e4) (e6) (a2) (v5)
  have v7 := p362 (M := M) (e2) ((show M from (t119 (M := M) (e4) (a2)))) ((show M from (t119 (M := M) (e6) (a2)))) (e1) (v0) (v6)
  exact v7
-- Actual MMB 2013 shrshl2
theorem p2013 (a0 : M) (a1 : M) (a2 : M)  : (t0 (t47 (M := M) (a1) (a2)) (t10 (M := M) (t119 (M := M) (t118 (M := M) (a0) (a1)) (a2)) (t119 (M := M) (a0) (t46 (M := M) (a2) (a1))))) := by
  let e0  : M := (t118 (M := M) (a0) (a1))
  let e1  : M := (t119 (M := M) (e0) (a1))
  let e2  : M := (t46 (M := M) (a2) (a1))
  let e4  : M := (t119 (M := M) (e1) (e2))
  let e7  : Prop := (t47 (M := M) (a1) (a2))
  let e8  : M := (t44 (M := M) (a1) (e2))
  let e9  : M := (t119 (M := M) (e0) (a2))
  have v0 := p1991 (M := M) (e1) (a0) (e2)
  have v1 := p2011 (M := M) (a0) (a1)
  have v2 := ((v0) (v1))
  have v3 := p2005 (M := M) (e0) (a1) (e2)
  have v4 := p860 (M := M) (a1) (a2)
  have v5 := p356 (M := M) (e7) (e8) (a2) (v4)
  have v6 := p1992 (M := M) (e7) (e0) (a2) (e8) (v5)
  have v7 := p363 (M := M) (e7) (e9) ((show M from (t119 (M := M) (e0) (e8)))) (e4) (v3) (v6)
  have v8 := p362 (M := M) (e7) (e9) (e4) ((show M from (t119 (M := M) (a0) (e2)))) (v2) (v7)
  exact v8
-- Actual MMB 2014 shreq0
theorem p2015 (a0 : Prop) (a1 : M) (a2 : M) (h0 : (t0 (a0) (t10 (M := M) (a1) (a2)))) : (t0 (a0) (t17 (M := M) (t120 (a1)) (t120 (a2)))) := by
  let e0 (u0 : M) : M := (t119 (M := M) (a1) u0)
  let e1 (u0 : M) : M := (t119 (M := M) (a2) u0)
  let e2 (u0 : M) : Prop := (t62 (M := M) (e0 u0))
  let e3 (u0 : M) : Prop := (t62 (M := M) (e1 u0))
  let e7  : Prop := (t0 (a0) ((show Prop from (t17 (M := M) ((show (M → Prop) from (t120 (a1)))) ((show (M → Prop) from (t120 (a2))))))))
  have v0 := fun z0 : M => p1990 (M := M) (a0) (a1) (a2) z0 (h0)
  have v1 := fun z0 : M => p1187 (M := M) (a0) (e0 z0) (e1 z0) (v0 z0)
  have v2 := p584 (M := M) (a0) (fun w1 : M => (e2 w1)) (fun w1 : M => (e3 w1)) ((fun w1 : M => v1 w1))
  have v3 : (e7) := (show (e7) from v2)
  exact v3
-- Actual MMB 2016 nseq
theorem p2016 (a0 : M) (a1 : M)  : (t0 (t10 (M := M) (a0) (a1)) (t17 (M := M) (t120 (a0)) (t120 (a1)))) := by
  let e0  : Prop := (t10 (M := M) (a0) (a1))
  have v0 := p8 (e0)
  have v1 := p2015 (M := M) (e0) (a0) (a1) (v0)
  exact v1
-- Actual MMB 2017 elnel
theorem p2017 (a0 : M) (a1 : M)  : (t3 (t16 (M := M) (a0) (t120 (a1))) (t62 (M := M) (t119 (M := M) (a1) (a0)))) := by
  let e0 (u0 : M) : Prop := (t10 (M := M) u0 (a0))
  let e1 (u0 : M) : M := (t119 (M := M) (a1) u0)
  let e2  : M := (t119 (M := M) (a1) (a0))
  let e3 (u0 : M) : Prop := (t62 (M := M) (e1 u0))
  let e4  : Prop := (t62 (M := M) (e2))
  let e7  : Prop := (t3 ((show Prop from (t16 (M := M) (a0) ((show (M → Prop) from (t120 (a1))))))) (e4))
  have v0 := fun z0 : M => p8 (e0 z0)
  have v1 := fun z0 : M => p1992 (M := M) (e0 z0) (a1) z0 (a0) (v0 z0)
  have v2 := fun z0 : M => p1187 (M := M) (e0 z0) (e1 z0) (e2) (v1 z0)
  have v3 := p593 (M := M) (a0) (fun w0 : M => (e3 w0)) (e4) ((fun w0 : M => v2 w0))
  have v4 : (e7) := (show (e7) from v3)
  exact v4
-- Actual MMB 2018 elneqd
theorem p2018 (a0 : Prop) (a1 : M) (a2 : M) (a3 : M) (a4 : M) (h0 : (t0 (a0) (t10 (M := M) (a1) (a2)))) (h1 : (t0 (a0) (t10 (M := M) (a3) (a4)))) : (t0 (a0) (t3 (t16 (M := M) (a1) (t120 (a3))) (t16 (M := M) (a2) (t120 (a4))))) := by
  have v0 := p2015 (M := M) (a0) (a3) (a4) (h1)
  have v1 := p576 (M := M) (a0) (a1) (a2) ((show (M → Prop) from (t120 (a3)))) ((show (M → Prop) from (t120 (a4)))) (h0) (v0)
  exact v1
-- Actual MMB 2019 elneq2d
theorem p2019 (a0 : Prop) (a1 : M) (a2 : M) (a3 : M) (h0 : (t0 (a0) (t10 (M := M) (a2) (a3)))) : (t0 (a0) (t3 (t16 (M := M) (a1) (t120 (a2))) (t16 (M := M) (a1) (t120 (a3))))) := by
  have v0 := p354 (M := M) (a0) (a1)
  have v1 := p2018 (M := M) (a0) (a1) (a1) (a2) (a3) (v0) (h0)
  exact v1
-- Actual MMB 2020 elneq2
theorem p2020 (a0 : M) (a1 : M) (a2 : M)  : (t0 (t10 (M := M) (a1) (a2)) (t3 (t16 (M := M) (a0) (t120 (a1))) (t16 (M := M) (a0) (t120 (a2))))) := by
  let e0  : Prop := (t10 (M := M) (a1) (a2))
  have v0 := p8 (e0)
  have v1 := p2019 (M := M) (e0) (a0) (a1) (a2) (v0)
  exact v1
-- Actual MMB 2021 elneq
theorem p2022 (a0 : Prop) (a1 : M) (a2 : M) (a3 : M) (h0 : (t0 (a0) (t10 (M := M) (a1) (a2)))) : (t0 (a0) (t10 (M := M) (t84 (M := M) (t120 (a1)) (a3)) (t84 (M := M) (t120 (a2)) (a3)))) := by
  have v0 := p2015 (M := M) (a0) (a1) (a2) (h0)
  have v1 := p1477 (M := M) (a0) ((show (M → Prop) from (t120 (a1)))) ((show (M → Prop) from (t120 (a2)))) (a3) (v0)
  exact v1
-- Actual MMB 2023 appneq1
theorem p2025 (a0 : M)  : (t3 (t16 (M := M) (t28 (M := M)) (t120 (a0))) (t62 (M := M) (a0))) := by
  let e0  : M := (t28 (M := M))
  let e3  : M := (t119 (M := M) (a0) (e0))
  have v0 := p149 ((show Prop from (t16 (M := M) (e0) ((show (M → Prop) from (t120 (a0))))))) ((show Prop from (t62 (M := M) (e3)))) ((show Prop from (t62 (M := M) (a0))))
  have v1 := p2017 (M := M) (e0) (a0)
  have v2 := ((v0) (v1))
  have v3 := p1188 (M := M) (e3) (a0)
  have v4 := p2003 (M := M) (a0)
  have v5 := ((v3) (v4))
  have v6 := ((v2) (v5))
  exact v6
-- Actual MMB 2026 elshr
theorem p2026 (a0 : M) (a1 : M) (a2 : M)  : (t3 (t16 (M := M) (a0) (t120 (t119 (M := M) (a1) (a2)))) (t16 (M := M) (t44 (M := M) (a0) (a2)) (t120 (a1)))) := by
  let e0  : M := (t119 (M := M) (a1) (a2))
  let e3  : M := (t119 (M := M) (e0) (a0))
  let e4  : Prop := (t62 (M := M) (e3))
  let e5  : M := (t44 (M := M) (a0) (a2))
  let e7  : Prop := (t16 (M := M) (e5) ((show (M → Prop) from (t120 (a1)))))
  let e12  : M := (t119 (M := M) (a1) (e5))
  let e14  : M := (t44 (M := M) (a2) (a0))
  have v0 := p149 ((show Prop from (t16 (M := M) (a0) ((show (M → Prop) from (t120 (e0))))))) (e4) (e7)
  have v1 := p2017 (M := M) (a0) (e0)
  have v2 := ((v0) (v1))
  have v3 := p152 (e4) ((show Prop from (t62 (M := M) (e12)))) (e7)
  have v4 := p1188 (M := M) (e3) (e12)
  have v5 := p342 (M := M) (e3) ((show M from (t119 (M := M) (a1) (e14)))) (e12)
  have v6 := p2005 (M := M) (a1) (a2) (a0)
  have v7 := ((v5) (v6))
  have v8 := p1993 (M := M) (a1) (e14) (e5)
  have v9 := p816 (M := M) (a2) (a0)
  have v10 := ((v8) (v9))
  have v11 := ((v7) (v10))
  have v12 := ((v4) (v11))
  have v13 := ((v3) (v12))
  have v14 := p2017 (M := M) (e5) (a1)
  have v15 := ((v13) (v14))
  have v16 := ((v2) (v15))
  exact v16
-- Actual MMB 2027 elshl
theorem p2027 (a0 : M) (a1 : M) (a2 : M)  : (t3 (t16 (M := M) (a0) (t120 (t118 (M := M) (a1) (a2)))) (t2 (t47 (M := M) (a2) (a0)) (t16 (M := M) (t46 (M := M) (a0) (a2)) (t120 (a1))))) := by
  let e0  : M := (t118 (M := M) (a1) (a2))
  let e3  : M := (t119 (M := M) (e0) (a0))
  let e4  : Prop := (t62 (M := M) (e3))
  let e5  : Prop := (t47 (M := M) (a2) (a0))
  let e6  : M := (t46 (M := M) (a0) (a2))
  let e8  : Prop := (t16 (M := M) (e6) ((show (M → Prop) from (t120 (a1)))))
  let e9  : Prop := (t2 (e5) (e8))
  let e14  : M := (t31 (M := M))
  let e15  : Prop := (t58 (M := M) (e14) (e3))
  let e16  : Prop := (t48 (M := M) (a0) (a2))
  let e18  : M := (t46 (M := M) (a2) (a0))
  let e19  : M := (t118 (M := M) (a1) (e18))
  let e23  : Prop := (t58 (M := M) (e14) (e19))
  let e28  : M := (t119 (M := M) (a1) (e6))
  have v0 := p149 ((show Prop from (t16 (M := M) (a0) ((show (M → Prop) from (t120 (e0))))))) (e4) (e9)
  have v1 := p2017 (M := M) (a0) (e0)
  have v2 := ((v0) (v1))
  have v3 := p1199 (M := M) (e3)
  have v4 := p41 (e5) (e15)
  have v5 := p931 (M := M) (a0) (a2)
  have v6 := p894 (M := M) (a0) (a2)
  have v7 := p2012 (M := M) (a1) (a2) (a0)
  have v8 := p11 (e16) ((show Prop from (t47 (M := M) (a0) (a2)))) ((show Prop from (t10 (M := M) (e3) (e19)))) (v6) (v7)
  have v9 := p1122 (M := M) (e16) (e14) (e3) (e19) (v8)
  have v10 := p940 (M := M) (a0) (a2)
  have v11 := p2001 (M := M) (a1) (e18)
  have v12 := p155 (e16) ((show Prop from (t48 (M := M) ((show M from (t28 (M := M)))) (e18)))) (e23) (v10) (v11)
  have v13 := p120 (e16) (e23) (e15) (v9) (v12)
  have v14 := p156 ((show Prop from (t1 (e5)))) (e16) (e15) (v5) (v13)
  have v15 := ((v4) (v14))
  have v16 := p155 (e4) ((show Prop from (t1 (e15)))) (e5) (v3) (v15)
  have v17 := p53 (e5) (e8)
  have v18 := p2017 (M := M) (e6) (a1)
  have v19 := p2013 (M := M) (a1) (a2) (a0)
  have v20 := p1187 (M := M) (e5) (e3) (e28) (v19)
  have v21 := p160 (e5) (e4) ((show Prop from (t62 (M := M) (e28)))) (e8) (v18) (v20)
  have v22 := p181 (e5) (e8)
  have v23 := p148 (e5) (e4) (e8) (e9) (v21) (v22)
  have v24 := p232 (e5) (e4) (e9) (v16) (v17) (v23)
  have v25 := ((v2) (v24))
  exact v25
-- Actual MMB 2028 elmodpow2
theorem p2031 (a0 : M) (a1 : M)  : (t3 (t16 (M := M) (a0) (t120 (t56 (M := M) (a1) (t31 (M := M))))) (t16 (M := M) (t29 (M := M) (a0)) (t120 (a1)))) := by
  let e1  : M := (t56 (M := M) (a1) ((show M from (t31 (M := M)))))
  let e4  : M := (t30 (M := M))
  let e5  : M := (t119 (M := M) (a1) (e4))
  let e7  : Prop := (t16 (M := M) (a0) ((show (M → Prop) from (t120 (e5)))))
  let e8  : M := (t29 (M := M) (a0))
  let e9  : (M → Prop) := (t120 (a1))
  let e10  : Prop := (t16 (M := M) (e8) (e9))
  let e16  : M := (t44 (M := M) (a0) (e4))
  have v0 := p151 ((show Prop from (t16 (M := M) (a0) ((show (M → Prop) from (t120 (e1))))))) (e7) (e10)
  have v1 := p2020 (M := M) (a0) (e5) (e1)
  have v2 := p2004 (M := M) (a1)
  have v3 := ((v1) (v2))
  have v4 := ((v0) (v3))
  have v5 := p149 (e7) ((show Prop from (t16 (M := M) (e16) (e9)))) (e10)
  have v6 := p2026 (M := M) (a0) (a1) (e4)
  have v7 := ((v5) (v6))
  have v8 := p572 (M := M) (e9) (e16) (e8)
  have v9 := p813 (M := M) (a0)
  have v10 := ((v8) (v9))
  have v11 := ((v7) (v10))
  have v12 := ((v4) (v11))
  exact v12
-- Actual MMB 2032 elb0

end ZF209.MM0ModelReplay
end

section
/-! unit: ModelLiteralBitMembershipCertificate (from ProofSources/ModelLiteralBitMembershipCertificate.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
open ZF209.MM0ModelPeano
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
def literalExponentGraph : ArithmeticSemiformula Nat 3 := descriptionGraph literalExponentHistoryFormula
lemma literalExponentGraph_eval (e : Nat → M) (y n b : M) :
 literalExponentGraph.Eval ![y,n,b] e ↔ y=t117 b n := (literalExponent_certificate e).correct ![n,b] y
lemma literalDivisionGraph_eval (e : Nat → M) (q a b : M) :
 (descriptionGraph literalDivisionPredicate).Eval ![q,a,b] e ↔ q=t56 a b :=
 (literalDivisionCertificate e).correct ![a,b] q
/-- Both bit index and original binary-set code are bound arithmetic arguments. -/
def literalBitMembershipFormula : ArithmeticSemiformula Nat 2 :=
 (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (literalExponentGraph ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 2) :> ((Semiterm.numeral 2) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge ((descriptionGraph literalDivisionPredicate) ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 1) :> (![]))))) (literalRemainderGraph ⇜ ((Semiterm.numeral 1) :> ((Semiterm.bvar 0) :> ((Semiterm.numeral 2) :> (![])))))))))
lemma literalBitMembershipFormula_eval (e : Nat → M) (k s : M) :
 literalBitMembershipFormula.Eval ![k,s] e ↔ t120 s k := by
 simp [literalBitMembershipFormula,Semiformula.eval_rew,Function.comp_def,Matrix.comp_vecCons',Matrix.empty_eq]
 have hv (x:M) : (fun _ : Fin 1=>x)=![x] := by
  funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 simp only [hv]
 simp only [literalExponentGraph_eval,literalDivisionGraph_eval,literalRemainderGraph_eval,exists_eq_left]
 simp [t120,t15,t62,t119,t31,t30,t29,t28,t10,eq_comm,one_add_one_eq_two]

def literalBitApplicationPredicate : ArithmeticSemiformula Nat 3 :=
 (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (literalPairGraph ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 1) :> (![]))))) (literalBitMembershipFormula ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 3) :> (![]))))))
lemma literalBitApplicationPredicate_eval (e : Nat → M) (y x s : M) :
 literalBitApplicationPredicate.Eval ![y,x,s] e ↔ t120 s (t63 x y) := by
 simp [literalBitApplicationPredicate,Semiformula.eval_rew,Function.comp_def,Matrix.comp_vecCons']
 have hv (x:M) : (fun _ : Fin 1=>x)=![x] := by
  funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 simp only [hv]
 change (∃p,literalPairGraph.Eval ![p,x,y] e ∧ literalBitMembershipFormula.Eval ![p,s] e) ↔ _
 simp only [literalPairGraph_eval,literalBitMembershipFormula_eval,exists_eq_left]
def literalBitApplication_certificate (e : Nat → M) :
 FunctionGraphCertificate e 2 (fun v=>t84 (t120 (v 1)) (v 0)) := by
 let p : FormulaCertificate e 3 (fun v=>t120 (v 2) (t63 (v 1) (v 0))) := {
  formula := literalBitApplicationPredicate
  correct := by
   intro v
   have hv : ![v 0,v 1,v 2]=v := by
    funext i; exact Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>Fin.cases rfl (fun l=>Fin.elim0 l) k) j) i
   rw [←hv]
   exact (literalBitApplicationPredicate_eval e (v 0) (v 1) (v 2)).symm }
 exact FunctionGraphCertificate.ofDescription p
end ZF209.MM0ModelReplay
end

section
/-! unit: ModelBitsetExtensionalityCertificate (from ProofSources/ModelBitsetExtensionalityCertificate.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
open ZF209.MM0ModelPeano
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
def bitsetExtensionalityFormula : ArithmeticSemiformula Nat 1 :=
 (@HArrow.hArrow _ _ _ Arrow.instHArrow (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.bvar 0), (Semiterm.bvar 1)]) (@HArrow.hArrow _ _ _ Arrow.instHArrow (literalBitMembershipFormula ⇜ ((Semiterm.bvar 0) :> ((Semiterm.fvar 0) :> (![])))) (literalBitMembershipFormula ⇜ ((Semiterm.bvar 0) :> ((Semiterm.fvar 1) :> (![]))))))) (∃¹ (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (literalExponentGraph ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 3) :> ((Semiterm.numeral 2) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (literalRemainderGraph ⇜ ((Semiterm.bvar 1) :> ((Semiterm.fvar 0) :> ((Semiterm.bvar 2) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (literalRemainderGraph ⇜ ((Semiterm.bvar 0) :> ((Semiterm.fvar 1) :> ((Semiterm.bvar 2) :> (![]))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LE.le ![(Semiterm.bvar 1), (Semiterm.bvar 0)]))))))))
lemma bitsetExtensionalityFormula_eval (e : Nat → M) (n : M) :
 bitsetExtensionalityFormula.Eval ![n] e ↔
 ((∀k,k<n → t120 (e 0) k → t120 (e 1) k) →
 t57 (e 0) (t117 2 n) ≤ t57 (e 1) (t117 2 n)) := by
 simp [bitsetExtensionalityFormula,Semiformula.eval_rew,Function.comp_def,Matrix.comp_vecCons',Matrix.empty_eq]
 have hv (x:M) : (fun _ : Fin 1=>x)=![x] := by
   funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 simp only [hv]
 simp only [literalBitMembershipFormula_eval,literalExponentGraph_eval,literalRemainderGraph_eval,exists_eq_left]
 simp

noncomputable def bitsetExtensionality_certificate (e : Nat → M) :
 FormulaCertificate e 1 (fun v =>
 (∀k,k<v 0 → t120 (e 0) k → t120 (e 1) k) →
 t57 (e 0) (t117 2 (v 0)) ≤ t57 (e 1) (t117 2 (v 0))) where
 formula := bitsetExtensionalityFormula
 correct := by
   intro v
   have hv : ![v 0]=v := by funext i; exact Fin.cases rfl (fun j=>Fin.elim0 j) i
   rw [←hv]
   exact (bitsetExtensionalityFormula_eval e (v 0)).symm
end ZF209.MM0ModelReplay
end

section
/-! unit: ModelReplay2038 (from ProofSources/ModelReplay2038.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
-- Actual MMB 2038 bndextle
theorem p2038 (a0 : M) (a1 : M) (a2 : M)  : (t0 (t8 (M := M) (fun x1_0 : M => (t0 (t48 (M := M) x1_0 (a2)) (t0 (t16 (M := M) x1_0 (t120 (a0))) (t16 (M := M) x1_0 (t120 (a1))))))) (t47 (M := M) (t57 (M := M) (a0) (t117 (M := M) (t31 (M := M)) (a2))) (t57 (M := M) (a1) (t117 (M := M) (t31 (M := M)) (a2))))) := by
  let e0 (u0 : M) : Prop := (t10 (M := M) u0 (a2))
  let e1 (u0 : M) (u1 : M) : Prop := (t48 (M := M) u1 u0)
  let e2 (u0 : M) : Prop := (t48 (M := M) u0 (a2))
  let e3  : (M → Prop) := (t120 (a0))
  let e4 (u0 : M) : Prop := (t16 (M := M) u0 (e3))
  let e5  : (M → Prop) := (t120 (a1))
  let e6 (u0 : M) : Prop := (t16 (M := M) u0 (e5))
  let e7 (u0 : M) : Prop := (t0 (e4 u0) (e6 u0))
  let e8 (u0 : M) (u1 : M) : Prop := (t0 (e1 u0 u1) (e7 u1))
  let e9 (u0 : M) : Prop := (t0 (e2 u0) (e7 u0))
  let e10  : M := (t31 (M := M))
  let e11 (u0 : M) : M := (t117 (M := M) (e10) u0)
  let e12  : M := (t117 (M := M) (e10) (a2))
  let e13 (u0 : M) : M := (t57 (M := M) (a0) (e11 u0))
  let e14  : M := (t57 (M := M) (a0) (e12))
  let e15 (u0 : M) : M := (t57 (M := M) (a1) (e11 u0))
  let e16  : M := (t57 (M := M) (a1) (e12))
  let e17 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e8 u0 x0_0)))
  let e18  : Prop := (t8 (M := M) (fun x0_0 : M => (e9 x0_0)))
  let e19 (u0 : M) : Prop := (t47 (M := M) (e13 u0) (e15 u0))
  let e20  : Prop := (t47 (M := M) (e14) (e16))
  let e21  : M := (t28 (M := M))
  let e22 (u0 : M) : Prop := (t10 (M := M) u0 (e21))
  let e23 (u0 : M) : Prop := (t48 (M := M) u0 (e21))
  let e24 (u0 : M) : Prop := (t0 (e23 u0) (e7 u0))
  let e25  : M := (t117 (M := M) (e10) (e21))
  let e26  : M := (t57 (M := M) (a0) (e25))
  let e27  : M := (t57 (M := M) (a1) (e25))
  let e28  : Prop := (t8 (M := M) (fun x0_0 : M => (e24 x0_0)))
  let e29  : Prop := (t47 (M := M) (e26) (e27))
  let e30 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 u1)
  let e31 (u0 : M) (u1 : M) : Prop := (t48 (M := M) u1 u0)
  let e32 (u0 : M) (u1 : M) : Prop := (t0 (e31 u0 u1) (e7 u1))
  let e33 (u0 : M) : M := (t117 (M := M) (e10) u0)
  let e34 (u0 : M) : M := (t57 (M := M) (a0) (e33 u0))
  let e35 (u0 : M) : M := (t57 (M := M) (a1) (e33 u0))
  let e36 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e32 u0 x0_0)))
  let e37 (u0 : M) : Prop := (t47 (M := M) (e34 u0) (e35 u0))
  let e38 (u0 : M) : M := (t29 (M := M) u0)
  let e39 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 (e38 u1))
  let e40 (u0 : M) (u1 : M) : Prop := (t48 (M := M) u1 (e38 u0))
  let e41 (u0 : M) (u1 : M) : Prop := (t0 (e40 u0 u1) (e7 u1))
  let e42 (u0 : M) : M := (t117 (M := M) (e10) (e38 u0))
  let e43 (u0 : M) : M := (t57 (M := M) (a0) (e42 u0))
  let e44 (u0 : M) : M := (t57 (M := M) (a1) (e42 u0))
  let e45 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e41 u0 x0_0)))
  let e46 (u0 : M) : Prop := (t47 (M := M) (e43 u0) (e44 u0))
  let e47  : M := (t30 (M := M))
  let e48  : M := (t57 (M := M) (a0) (e47))
  let e54  : Prop := (t47 (M := M) (e21) (e27))
  let e56 (u0 : M) : Prop := (t48 (M := M) u0 (e38 u0))
  let e57 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u1 u0)
  let e58 (u0 : M) : Prop := (t16 (M := M) u0 (e3))
  let e59 (u0 : M) : Prop := (t16 (M := M) u0 (e5))
  let e60 (u0 : M) : Prop := (t0 (e58 u0) (e59 u0))
  let e61 (u0 : M) : Prop := (t0 (e56 u0) (e60 u0))
  let e62 (u0 : M) : M := (t56 (M := M) (e43 u0) (e33 u0))
  let e63 (u0 : M) : M := (t45 (M := M) (e33 u0) (e62 u0))
  let e64 (u0 : M) : M := (t57 (M := M) (e43 u0) (e33 u0))
  let e65 (u0 : M) : M := (t44 (M := M) (e63 u0) (e64 u0))
  let e66 (u0 : M) : M := (t56 (M := M) (e44 u0) (e33 u0))
  let e67 (u0 : M) : M := (t45 (M := M) (e33 u0) (e66 u0))
  let e68 (u0 : M) : M := (t57 (M := M) (e44 u0) (e33 u0))
  let e69 (u0 : M) : M := (t44 (M := M) (e67 u0) (e68 u0))
  let e70 (u0 : M) : Prop := (t10 (M := M) (e65 u0) (e43 u0))
  let e71 (u0 : M) : Prop := (t10 (M := M) (e69 u0) (e44 u0))
  let e72 (u0 : M) : Prop := (t47 (M := M) (e65 u0) (e69 u0))
  let e73 (u0 : M) : Prop := (t3 (e72 u0) (e46 u0))
  let e74 (u0 : M) : Prop := (t0 (e71 u0) (e73 u0))
  let e75 (u0 : M) : M := (t56 (M := M) (a0) (e33 u0))
  let e76 (u0 : M) : M := (t57 (M := M) (e75 u0) (e10))
  let e77 (u0 : M) : M := (t45 (M := M) (e33 u0) (e76 u0))
  let e78 (u0 : M) : M := (t44 (M := M) (e77 u0) (e34 u0))
  let e79 (u0 : M) : M := (t56 (M := M) (a1) (e33 u0))
  let e80 (u0 : M) : M := (t57 (M := M) (e79 u0) (e10))
  let e81 (u0 : M) : M := (t45 (M := M) (e33 u0) (e80 u0))
  let e82 (u0 : M) : M := (t44 (M := M) (e81 u0) (e35 u0))
  let e83 (u0 : M) : M := (t45 (M := M) (e33 u0) (e10))
  let e84 (u0 : M) : M := (t57 (M := M) (a0) (e83 u0))
  let e85 (u0 : M) : M := (t56 (M := M) (e84 u0) (e33 u0))
  let e86 (u0 : M) : Prop := (t10 (M := M) (e42 u0) (e83 u0))
  let e87 (u0 : M) : Prop := (t10 (M := M) (e43 u0) (e84 u0))
  let e88 (u0 : M) : Prop := (t10 (M := M) (e62 u0) (e85 u0))
  let e89 (u0 : M) : Prop := (t10 (M := M) (e76 u0) (e85 u0))
  let e90 (u0 : M) : Prop := (t10 (M := M) (e62 u0) (e76 u0))
  let e91 (u0 : M) : Prop := (t0 (e89 u0) (e90 u0))
  let e92 (u0 : M) : Prop := (t10 (M := M) (e63 u0) (e77 u0))
  let e93 (u0 : M) : Prop := (t10 (M := M) (e64 u0) (e34 u0))
  let e94 (u0 : M) : Prop := (t10 (M := M) (e65 u0) (e78 u0))
  let e95 (u0 : M) : Prop := (t0 (e93 u0) (e94 u0))
  let e96 (u0 : M) : Prop := (t47 (M := M) u0 (e38 u0))
  let e97 (u0 : M) : Prop := (t58 (M := M) (e33 u0) (e42 u0))
  let e98 (u0 : M) : Prop := (t10 (M := M) (e69 u0) (e82 u0))
  let e99 (u0 : M) : Prop := (t47 (M := M) (e78 u0) (e82 u0))
  let e100 (u0 : M) : Prop := (t3 (e72 u0) (e99 u0))
  let e101 (u0 : M) : Prop := (t0 (e98 u0) (e100 u0))
  let e102 (u0 : M) : M := (t57 (M := M) (a1) (e83 u0))
  let e103 (u0 : M) : M := (t56 (M := M) (e102 u0) (e33 u0))
  let e104 (u0 : M) : Prop := (t10 (M := M) (e44 u0) (e102 u0))
  let e105 (u0 : M) : Prop := (t10 (M := M) (e66 u0) (e103 u0))
  let e106 (u0 : M) : Prop := (t10 (M := M) (e80 u0) (e103 u0))
  let e107 (u0 : M) : Prop := (t10 (M := M) (e66 u0) (e80 u0))
  let e108 (u0 : M) : Prop := (t0 (e106 u0) (e107 u0))
  let e109 (u0 : M) : Prop := (t10 (M := M) (e67 u0) (e81 u0))
  let e110 (u0 : M) : Prop := (t10 (M := M) (e68 u0) (e35 u0))
  let e111 (u0 : M) : Prop := (t0 (e110 u0) (e98 u0))
  let e112 (u0 : M) : Prop := (t52 (M := M) (e76 u0))
  let e113 (u0 : M) : Prop := (t47 (M := M) (e76 u0) (e80 u0))
  let e114 (u0 : M) : Prop := (t51 (M := M) (e76 u0))
  let e115 (u0 : M) : Prop := (t51 (M := M) (e80 u0))
  let e116 (u0 : M) : Prop := (t0 (e114 u0) (e115 u0))
  let e117 (u0 : M) : Prop := (t3 (e113 u0) (e116 u0))
  let e118 (u0 : M) : Prop := (t62 (M := M) (e75 u0))
  let e119 (u0 : M) : Prop := (t3 (e58 u0) (e118 u0))
  let e120 (u0 : M) : Prop := (t62 (M := M) (e79 u0))
  let e121 (u0 : M) : Prop := (t3 (e59 u0) (e120 u0))
  let e122 (u0 : M) : Prop := (t2 (e60 u0) (e37 u0))
  let e123 (u0 : M) : Prop := (t47 (M := M) (e77 u0) (e81 u0))
  let e124 (u0 : M) : Prop := (t0 (e37 u0) (e46 u0))
  let e125 (u0 : M) : Prop := (t0 (e36 u0) (e37 u0))
  let e126 (u0 : M) : Prop := (t0 (e45 u0) (e37 u0))
  let e127 (u0 : M) : Prop := (t0 (e45 u0) (e46 u0))
  let e128 (u0 : M) : Prop := (t0 (e17 u0) (e19 u0))
  let e129  : Prop := (t0 (e28) (e29))
  let e130  : Prop := (t0 (e18) (e20))
  let ee : Nat → M := fun i => Nat.casesOn i a0 (fun _ => a1)
  let inductionCertificate : ZF209.MM0ModelPeano.FormulaCertificate ee 1 (fun v => e128 (v 0)) := {
    formula := (bitsetExtensionality_certificate ee).formula
    correct := by
      intro v
      classical
      simpa [e128,e17,e19,e8,e1,e7,e4,e6,e3,e5,e13,e15,e11,e10,ee,t0,t1,t8,t16,t31,t30,t29,t28,literalLt_order,literalLe_order,one_add_one_eq_two] using
        (bitsetExtensionality_certificate ee).correct v
  }
  have v0 := fun z0 : M => p8 (e0 z0)
  have v1 := fun z0 : M => fun z1 : M => p890 (M := M) (e0 z0) z1 z0 (a2) (v0 z0)
  have v2 := fun z0 : M => fun z1 : M => p191 (e0 z0) (e1 z0 z1) (e2 z1) (e7 z1) (v1 z0 z1)
  have v3 := fun z0 : M => p371 (M := M) (e0 z0) (fun w1 : M => (e8 z0 w1)) (fun w1 : M => (e9 w1)) ((fun w1 : M => v2 z0 w1))
  have v4 := fun z0 : M => p1963 (M := M) (e0 z0) (e10) z0 (a2) (v0 z0)
  have v5 := fun z0 : M => p1069 (M := M) (e0 z0) (a0) (e11 z0) (e12) (v4 z0)
  have v6 := fun z0 : M => p1069 (M := M) (e0 z0) (a1) (e11 z0) (e12) (v4 z0)
  have v7 := fun z0 : M => p850 (M := M) (e0 z0) (e13 z0) (e14) (e15 z0) (e16) (v5 z0) (v6 z0)
  have v8 := fun z0 : M => p188 (e0 z0) (e17 z0) (e18) (e19 z0) (e20) (v3 z0) (v7 z0)
  have v9 := fun z0 : M => p8 (e22 z0)
  have v10 := fun z0 : M => fun z1 : M => p890 (M := M) (e22 z0) z1 z0 (e21) (v9 z0)
  have v11 := fun z0 : M => fun z1 : M => p191 (e22 z0) (e1 z0 z1) (e23 z1) (e7 z1) (v10 z0 z1)
  have v12 := fun z0 : M => p371 (M := M) (e22 z0) (fun w1 : M => (e8 z0 w1)) (fun w1 : M => (e24 w1)) ((fun w1 : M => v11 z0 w1))
  have v13 := fun z0 : M => p1963 (M := M) (e22 z0) (e10) z0 (e21) (v9 z0)
  have v14 := fun z0 : M => p1069 (M := M) (e22 z0) (a0) (e11 z0) (e25) (v13 z0)
  have v15 := fun z0 : M => p1069 (M := M) (e22 z0) (a1) (e11 z0) (e25) (v13 z0)
  have v16 := fun z0 : M => p850 (M := M) (e22 z0) (e13 z0) (e26) (e15 z0) (e27) (v14 z0) (v15 z0)
  have v17 := fun z0 : M => p188 (e22 z0) (e17 z0) (e28) (e19 z0) (e29) (v12 z0) (v16 z0)
  have v18 := fun z0 : M => fun z1 : M => p8 (e30 z0 z1)
  have v19 := fun z0 : M => fun z1 : M => fun z2 : M => p890 (M := M) (e30 z0 z1) z2 z0 z1 (v18 z0 z1)
  have v20 := fun z0 : M => fun z1 : M => fun z2 : M => p191 (e30 z0 z1) (e1 z0 z2) (e31 z1 z2) (e7 z2) (v19 z0 z1 z2)
  have v21 := fun z0 : M => fun z1 : M => p371 (M := M) (e30 z0 z1) (fun w1 : M => (e8 z0 w1)) (fun w1 : M => (e32 z1 w1)) ((fun w1 : M => v20 z0 z1 w1))
  have v22 := fun z0 : M => fun z1 : M => p1963 (M := M) (e30 z0 z1) (e10) z0 z1 (v18 z0 z1)
  have v23 := fun z0 : M => fun z1 : M => p1069 (M := M) (e30 z0 z1) (a0) (e11 z0) (e33 z1) (v22 z0 z1)
  have v24 := fun z0 : M => fun z1 : M => p1069 (M := M) (e30 z0 z1) (a1) (e11 z0) (e33 z1) (v22 z0 z1)
  have v25 := fun z0 : M => fun z1 : M => p850 (M := M) (e30 z0 z1) (e13 z0) (e34 z1) (e15 z0) (e35 z1) (v23 z0 z1) (v24 z0 z1)
  have v26 := fun z0 : M => fun z1 : M => p188 (e30 z0 z1) (e17 z0) (e36 z1) (e19 z0) (e37 z1) (v21 z0 z1) (v25 z0 z1)
  have v27 := fun z0 : M => fun z1 : M => p8 (e39 z0 z1)
  have v28 := fun z0 : M => fun z1 : M => fun z2 : M => p890 (M := M) (e39 z0 z1) z2 z0 (e38 z1) (v27 z0 z1)
  have v29 := fun z0 : M => fun z1 : M => fun z2 : M => p191 (e39 z0 z1) (e1 z0 z2) (e40 z1 z2) (e7 z2) (v28 z0 z1 z2)
  have v30 := fun z0 : M => fun z1 : M => p371 (M := M) (e39 z0 z1) (fun w1 : M => (e8 z0 w1)) (fun w1 : M => (e41 z1 w1)) ((fun w1 : M => v29 z0 z1 w1))
  have v31 := fun z0 : M => fun z1 : M => p1963 (M := M) (e39 z0 z1) (e10) z0 (e38 z1) (v27 z0 z1)
  have v32 := fun z0 : M => fun z1 : M => p1069 (M := M) (e39 z0 z1) (a0) (e11 z0) (e42 z1) (v31 z0 z1)
  have v33 := fun z0 : M => fun z1 : M => p1069 (M := M) (e39 z0 z1) (a1) (e11 z0) (e42 z1) (v31 z0 z1)
  have v34 := fun z0 : M => fun z1 : M => p850 (M := M) (e39 z0 z1) (e13 z0) (e43 z1) (e15 z0) (e44 z1) (v32 z0 z1) (v33 z0 z1)
  have v35 := fun z0 : M => fun z1 : M => p188 (e39 z0 z1) (e17 z0) (e45 z1) (e19 z0) (e46 z1) (v30 z0 z1) (v34 z0 z1)
  have v36 := p853 (M := M) (e26) (e21) (e27)
  have v37 := p342 (M := M) (e26) (e48) (e21)
  have v38 := p1070 (M := M) (a0) (e25) (e47)
  have v39 := p1965 (M := M) (e10)
  have v40 := ((v38) (v39))
  have v41 := ((v37) (v40))
  have v42 := p1082 (M := M) (a0)
  have v43 := ((v41) (v42))
  have v44 := ((v36) (v43))
  have v45 := p868 (M := M) (e27)
  have v46 := p118 (e54) (e29) (v44) (v45)
  have v47 := p4 (e28) (e29) (v46)
  have v48 := fun z0 : M => p902 (M := M) z0
  have v49 := fun z0 : M => fun z1 : M => p899 (M := M) z1 z0 (e38 z0)
  have v50 := fun z0 : M => fun z1 : M => p7 (e31 z0 z1) (e56 z0) (e40 z0 z1) (v48 z0) (v49 z0 z1)
  have v51 := fun z0 : M => fun z1 : M => p29 (e31 z0 z1) (e40 z0 z1) (e7 z1) (v50 z0 z1)
  have v52 := fun z0 : M => p337 (M := M) (fun w0 : M => (e41 z0 w0)) (fun w0 : M => (e32 z0 w0)) ((fun w0 : M => v51 z0 w0))
  have v53 := fun z0 : M => p29 (e45 z0) (e36 z0) (e37 z0) (v52 z0)
  have v54 := fun z0 : M => fun z1 : M => p889 (M := M) z1 z0 (e38 z0)
  have v55 := fun z0 : M => fun z1 : M => p572 (M := M) (e3) z1 z0
  have v56 := fun z0 : M => fun z1 : M => p572 (M := M) (e5) z1 z0
  have v57 := fun z0 : M => fun z1 : M => p188 (e57 z0 z1) (e4 z1) (e58 z0) (e6 z1) (e59 z0) (v55 z0 z1) (v56 z0 z1)
  have v58 := fun z0 : M => fun z1 : M => p188 (e57 z0 z1) (e40 z0 z1) (e56 z0) (e7 z1) (e60 z0) (v54 z0 z1) (v57 z0 z1)
  have v59 := fun z0 : M => p440 (M := M) z0 (fun w0 : M => (e41 z0 w0)) (e61 z0) ((fun w0 : M => v58 z0 w0))
  have v60 := fun z0 : M => p7 (e45 z0) (e56 z0) (e60 z0) (v48 z0) (v59 z0)
  have v61 := fun z0 : M => p851 (M := M) (e65 z0) (e43 z0) (e69 z0) (e44 z0)
  have v62 := fun z0 : M => p1077 (M := M) (e43 z0) (e33 z0)
  have v63 := fun z0 : M => ((v61 z0) (v62 z0))
  have v64 := fun z0 : M => p1077 (M := M) (e44 z0) (e33 z0)
  have v65 := fun z0 : M => ((v63 z0) (v64 z0))
  have v66 := fun z0 : M => p851 (M := M) (e65 z0) (e78 z0) (e69 z0) (e82 z0)
  have v67 := fun z0 : M => b790 (M := M) (e63 z0) (e77 z0) (e64 z0) (e34 z0)
  have v68 := fun z0 : M => p805 (M := M) (e33 z0) (e62 z0) (e76 z0)
  have v69 := fun z0 : M => p344 (M := M) (e62 z0) (e85 z0) (e76 z0)
  have v70 := fun z0 : M => p1062 (M := M) (e43 z0) (e84 z0) (e33 z0)
  have v71 := fun z0 : M => p1070 (M := M) (a0) (e42 z0) (e83 z0)
  have v72 := fun z0 : M => p1967 (M := M) (e10) z0
  have v73 := fun z0 : M => ((v71 z0) (v72 z0))
  have v74 := fun z0 : M => ((v70 z0) (v73 z0))
  have v75 := fun z0 : M => ((v69 z0) (v74 z0))
  have v76 := fun z0 : M => p1111 (M := M) (a0) (e33 z0) (e10)
  have v77 := fun z0 : M => ((v75 z0) (v76 z0))
  have v78 := fun z0 : M => ((v68 z0) (v77 z0))
  have v79 := fun z0 : M => ((v67 z0) (v78 z0))
  have v80 := fun z0 : M => p1180 (M := M) (a0) (e33 z0) (e42 z0)
  have v81 := fun z0 : M => p1977 (M := M) (e10) z0 (e38 z0)
  have v82 := fun z0 : M => p867 (M := M) z0
  have v83 := fun z0 : M => ((v81 z0) (v82 z0))
  have v84 := fun z0 : M => ((v80 z0) (v83 z0))
  have v85 := fun z0 : M => ((v79 z0) (v84 z0))
  have v86 := fun z0 : M => ((v66 z0) (v85 z0))
  have v87 := fun z0 : M => b790 (M := M) (e67 z0) (e81 z0) (e68 z0) (e35 z0)
  have v88 := fun z0 : M => p805 (M := M) (e33 z0) (e66 z0) (e80 z0)
  have v89 := fun z0 : M => p344 (M := M) (e66 z0) (e103 z0) (e80 z0)
  have v90 := fun z0 : M => p1062 (M := M) (e44 z0) (e102 z0) (e33 z0)
  have v91 := fun z0 : M => p1070 (M := M) (a1) (e42 z0) (e83 z0)
  have v92 := fun z0 : M => ((v91 z0) (v72 z0))
  have v93 := fun z0 : M => ((v90 z0) (v92 z0))
  have v94 := fun z0 : M => ((v89 z0) (v93 z0))
  have v95 := fun z0 : M => p1111 (M := M) (a1) (e33 z0) (e10)
  have v96 := fun z0 : M => ((v94 z0) (v95 z0))
  have v97 := fun z0 : M => ((v88 z0) (v96 z0))
  have v98 := fun z0 : M => ((v87 z0) (v97 z0))
  have v99 := fun z0 : M => p1180 (M := M) (a1) (e33 z0) (e42 z0)
  have v100 := fun z0 : M => ((v99 z0) (v83 z0))
  have v101 := fun z0 : M => ((v98 z0) (v100 z0))
  have v102 := fun z0 : M => ((v86 z0) (v101 z0))
  have v103 := fun z0 : M => p884 (M := M) (e33 z0) (e76 z0) (e80 z0)
  have v104 := fun z0 : M => p1008 (M := M) (e76 z0) (e80 z0)
  have v105 := fun z0 : M => p1149 (M := M) (e75 z0)
  have v106 := fun z0 : M => ((v104 z0) (v105 z0))
  have v107 := fun z0 : M => p1198 (M := M) (e75 z0)
  have v108 := fun z0 : M => p1198 (M := M) (e79 z0)
  have v109 := fun z0 : M => p2017 (M := M) z0 (a0)
  have v110 : (∀ z0 : M, (e119 z0)) := (show (∀ z0 : M, (e119 z0)) from v109)
  have v111 := fun z0 : M => p2017 (M := M) z0 (a1)
  have v112 : (∀ z0 : M, (e121 z0)) := (show (∀ z0 : M, (e121 z0)) from v111)
  have v113 := fun z0 : M => p53 (e60 z0) (e37 z0)
  have v114 := fun z0 : M => p163 (e122 z0) (e58 z0) (e59 z0) (e120 z0) (v112 z0) (v113 z0)
  have v115 := fun z0 : M => p162 (e122 z0) (e118 z0) (e58 z0) (e120 z0) (v110 z0) (v114 z0)
  have v116 := fun z0 : M => p163 (e122 z0) (e118 z0) (e120 z0) (e115 z0) (v108 z0) (v115 z0)
  have v117 := fun z0 : M => p162 (e122 z0) (e114 z0) (e118 z0) (e115 z0) (v107 z0) (v116 z0)
  have v118 := fun z0 : M => p154 (e122 z0) (e116 z0) (e113 z0) (v106 z0) (v117 z0)
  have v119 := fun z0 : M => p10 (e122 z0) (e113 z0) (e123 z0) (v103 z0) (v118 z0)
  have v120 := fun z0 : M => p54 (e60 z0) (e37 z0)
  have v121 := fun z0 : M => p881 (M := M) (e122 z0) (e77 z0) (e81 z0) (e34 z0) (e35 z0) (v119 z0) (v120 z0)
  have v122 := fun z0 : M => p154 (e122 z0) (e99 z0) (e72 z0) (v102 z0) (v121 z0)
  have v123 := fun z0 : M => p153 (e122 z0) (e72 z0) (e46 z0) (v65 z0) (v122 z0)
  have v124 := fun z0 : M => p84 (e60 z0) (e37 z0) (e46 z0) (v123 z0)
  have v125 := fun z0 : M => p11 (e45 z0) (e60 z0) (e124 z0) (v60 z0) (v124 z0)
  have v126 := fun z0 : M => p5 (e45 z0) (e37 z0) (e46 z0) (v125 z0)
  have v127 := fun z0 : M => p11 (e125 z0) (e126 z0) (e127 z0) (v53 z0) (v126 z0)
  have v128 := p741 (M := M) ee (fun w1 : M => (a2)) (fun w0 : M => (e128 w0)) (fun w1 : M => (e129)) (fun w1 : M => (e130)) (fun w1 : M => (e125 w1)) (fun w1 : M => (e127 w1)) inductionCertificate ((fun w0 : M => (fun w1 : M => v8 w0))) ((fun w0 : M => (fun w1 : M => v17 w0))) ((fun w0 : M => (fun w1 : M => v26 w0 w1))) ((fun w0 : M => (fun w1 : M => v35 w0 w1))) ((fun w1 : M => v47)) ((fun w1 : M => v127 w1)) 0
  exact v128

end ZF209.MM0ModelReplay
end

section
/-! unit: ModelReplay2086 (from ProofSources/ModelReplay2086.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
-- Actual MMB 2039 bndext
theorem p2040 (a0 : M) (a1 : M)  : (t0 (t18 (M := M) (t120 (a0)) (t120 (a1))) (t47 (M := M) (a0) (a1))) := by
  let e0  : M := (t31 (M := M))
  let e1  : M := (t55 (M := M) (a0) (a1))
  let e2  : M := (t117 (M := M) (e0) (e1))
  let e3  : M := (t57 (M := M) (a0) (e2))
  let e4  : M := (t57 (M := M) (a1) (e2))
  let e13  : Prop := (t47 (M := M) (e3) (e4))
  let e20  : (M → Prop) := (t120 (a0))
  let e21 (u0 : M) : Prop := (t16 (M := M) u0 (e20))
  let e22  : (M → Prop) := (t120 (a1))
  let e23 (u0 : M) : Prop := (t16 (M := M) u0 (e22))
  let e24 (u0 : M) : Prop := (t0 (e21 u0) (e23 u0))
  let e25 (u0 : M) : Prop := (t48 (M := M) u0 (e1))
  let e26 (u0 : M) : Prop := (t0 (e25 u0) (e24 u0))
  let e27  : Prop := (t18 (M := M) (e20) (e22))
  let e28  : Prop := (t8 (M := M) (fun x0_0 : M => (e26 x0_0)))
  let e29  : Prop := (t0 (e27) (e28))
  have v0 := p851 (M := M) (e3) (a0) (e4) (a1)
  have v1 := p1099 (M := M) (a0) (e2)
  have v2 := p897 (M := M) (a0) (e1) (e2)
  have v3 := p1048 (M := M) (a0) (a1)
  have v4 := ((v2) (v3))
  have v5 := p1974 (M := M) (e0) (e1)
  have v6 := p920 (M := M)
  have v7 := ((v5) (v6))
  have v8 := ((v4) (v7))
  have v9 := ((v1) (v8))
  have v10 := ((v0) (v9))
  have v11 := p1099 (M := M) (a1) (e2)
  have v12 := p897 (M := M) (a1) (e1) (e2)
  have v13 := p1049 (M := M) (a0) (a1)
  have v14 := ((v12) (v13))
  have v15 := ((v14) (v7))
  have v16 := ((v11) (v15))
  have v17 := ((v10) (v16))
  have v18 := p2038 (M := M) (a0) (a1) (e1)
  have v19 := fun z0 : M => b0 (e24 z0) (e25 z0)
  have v20 := p337 (M := M) (fun w0 : M => (e24 w0)) (fun w0 : M => (e26 w0)) ((fun w0 : M => v19 w0))
  have v21 : (e29) := (show (e29) from v20)
  have v22 := p10 (e27) (e28) (e13) (v18) (v21)
  have v23 := p153 (e27) (e13) ((show Prop from (t47 (M := M) (a0) (a1)))) (v17) (v22)
  exact v23
-- Actual MMB 2041 axext
theorem p2041 (a0 : M) (a1 : M)  : (t0 (t17 (M := M) (t120 (a0)) (t120 (a1))) (t10 (M := M) (a0) (a1))) := by
  let e0  : (M → Prop) := (t120 (a0))
  let e1  : (M → Prop) := (t120 (a1))
  let e2  : Prop := (t17 (M := M) (e0) (e1))
  have v0 := p2040 (M := M) (a0) (a1)
  have v1 := p611 (M := M) (e0) (e1)
  have v2 := p10 (e2) ((show Prop from (t18 (M := M) (e0) (e1)))) ((show Prop from (t47 (M := M) (a0) (a1)))) (v0) (v1)
  have v3 := p2040 (M := M) (a1) (a0)
  have v4 := p612 (M := M) (e0) (e1)
  have v5 := p10 (e2) ((show Prop from (t18 (M := M) (e1) (e0)))) ((show Prop from (t47 (M := M) (a1) (a0)))) (v3) (v4)
  have v6 := p874 (M := M) (e2) (a0) (a1) (v2) (v5)
  exact v6
-- Actual MMB 2042 nsinj
theorem p2042 (a0 : M) (a1 : M)  : (t3 (t17 (M := M) (t120 (a0)) (t120 (a1))) (t10 (M := M) (a0) (a1))) := by
  have v0 := p2041 (M := M) (a0) (a1)
  have v1 := p2016 (M := M) (a0) (a1)
  have v2 := p112 ((show Prop from (t17 (M := M) ((show (M → Prop) from (t120 (a0)))) ((show (M → Prop) from (t120 (a1))))))) ((show Prop from (t10 (M := M) (a0) (a1)))) (v0) (v1)
  exact v2
-- Actual MMB 2043 ellt
theorem p2043 (a0 : M) (a1 : M)  : (t0 (t16 (M := M) (a0) (t120 (a1))) (t48 (M := M) (a0) (a1))) := by
  let e0  : M := (t119 (M := M) (a1) (a0))
  let e1  : Prop := (t48 (M := M) (a0) (a1))
  let e2  : M := (t31 (M := M))
  let e3  : M := (t57 (M := M) (e0) (e2))
  let e4  : M := (t28 (M := M))
  let e5  : Prop := (t10 (M := M) (e3) (e4))
  let e6  : Prop := (t1 (e1))
  let e8  : Prop := (t51 (M := M) (e3))
  let e10  : Prop := (t0 ((show Prop from (t0 (e6) (e5)))) ((show Prop from (t0 (e8) (e1)))))
  let e11  : M := (t117 (M := M) (e2) (a0))
  let e13  : Prop := (t10 (M := M) (e0) (e4))
  let e14  : Prop := (t48 (M := M) (a1) (e11))
  let e16  : Prop := (t0 ((show Prop from (t13 (M := M) (e11) (e4)))) ((show Prop from (t3 (e13) (e14)))))
  let e20  : Prop := (t47 (M := M) (a1) (a0))
  let e22  : Prop := (t62 (M := M) (e0))
  have v0 := p2017 (M := M) (a0) (a1)
  have v1 := p1198 (M := M) (e0)
  have v2 := p41 (e1) (e5)
  have v3 : (e10) := (show (e10) from v2)
  have v4 := p932 (M := M) (a1) (a0)
  have v5 := p1081 (M := M) (e2)
  have v6 := p1109 (M := M) (a1) (e11)
  have v7 : (e16) := (show (e16) from v6)
  have v8 := p1973 (M := M) (a0)
  have v9 := ((v7) (v8))
  have v10 := p1974 (M := M) (e2) (a0)
  have v11 := p920 (M := M)
  have v12 := ((v10) (v11))
  have v13 := p897 (M := M) (a1) (a0) (e11)
  have v14 := p7 (e20) ((show Prop from (t48 (M := M) (a0) (e11)))) (e14) (v12) (v13)
  have v15 := p154 (e20) (e14) (e13) (v9) (v14)
  have v16 := p1067 (M := M) (e20) (e0) (e4) (e2) (v15)
  have v17 := p362 (M := M) (e20) (e3) ((show M from (t57 (M := M) (e4) (e2)))) (e4) (v5) (v16)
  have v18 := p156 (e6) (e20) (e5) (v4) (v17)
  have v19 := ((v3) (v18))
  have v20 := p155 (e22) (e8) (e1) (v1) (v19)
  have v21 := p155 ((show Prop from (t16 (M := M) (a0) ((show (M → Prop) from (t120 (a1))))))) (e22) (e1) (v0) (v20)
  exact v21
-- Actual MMB 2044 el02
theorem p2044 (a0 : M)  : (t1 (t16 (M := M) (a0) (t120 (t28 (M := M))))) := by
  let e0  : M := (t28 (M := M))
  have v0 := p2043 (M := M) (a0) (e0)
  have v1 := p904 (M := M) (a0)
  have v2 := p48 ((show Prop from (t48 (M := M) (a0) (e0)))) ((show Prop from (t16 (M := M) (a0) ((show (M → Prop) from (t120 (e0))))))) (v0) (v1)
  exact v2
-- Actual MMB 2046 ss01
theorem p2046 (a0 : (M → Prop))  : (t18 (M := M) (t120 (t28 (M := M))) (a0)) := by
  let e1  : (M → Prop) := (t120 ((show M from (t28 (M := M)))))
  let e2 (u0 : M) : Prop := (t16 (M := M) u0 (e1))
  let e3 (u0 : M) : Prop := (t16 (M := M) u0 (a0))
  let e4 (u0 : M) : Prop := (t1 (e2 u0))
  let e5 (u0 : M) : Prop := (t0 (e2 u0) (e3 u0))
  let e6  : Prop := (t18 (M := M) (e1) (a0))
  have v0 := fun z0 : M => p22 (e2 z0) (e3 z0)
  have v1 := fun z0 : M => p2044 (M := M) z0
  have v2 := fun z0 : M => b3 (e4 z0) (e5 z0) (v0 z0) (v1 z0)
  have v3 := b325 (M := M) (fun w0 : M => (e5 w0)) ((fun w0 : M => v2 w0))
  have v4 : (e6) := (show (e6) from v3)
  exact v4
-- Actual MMB 2047 ss02
theorem p2047 (a0 : (M → Prop))  : (t3 (t18 (M := M) (a0) (t120 (t28 (M := M)))) (t17 (M := M) (a0) (t120 (t28 (M := M))))) := by
  let e1  : (M → Prop) := (t120 ((show M from (t28 (M := M)))))
  let e2  : Prop := (t18 (M := M) (a0) (e1))
  let e4  : Prop := (t17 (M := M) (a0) (e1))
  have v0 := p2046 (M := M) (a0)
  have v1 := p613 (M := M) (a0) (e1)
  have v2 := p7 (e2) ((show Prop from (t18 (M := M) (e1) (a0)))) (e4) (v0) (v1)
  have v3 := p2046 (M := M) (e1)
  have v4 := p603 (M := M) (a0) (e1) (e1)
  have v5 := p122 (e4) ((show Prop from (t18 (M := M) (e1) (e1)))) (e2) (v3) (v4)
  have v6 := p112 (e2) (e4) (v2) (v5)
  exact v6
-- Actual MMB 2048 eq0al
theorem p2048 (a0 : (M → Prop))  : (t3 (t17 (M := M) (a0) (t120 (t28 (M := M)))) (t8 (M := M) (fun x1_0 : M => (t1 (t16 (M := M) x1_0 (a0)))))) := by
  let e0 (u0 : M) : Prop := (t16 (M := M) u0 (a0))
  let e2  : (M → Prop) := (t120 ((show M from (t28 (M := M)))))
  let e3 (u0 : M) : Prop := (t16 (M := M) u0 (e2))
  let e4 (u0 : M) : Prop := (t3 (e0 u0) (e3 u0))
  let e5  : Prop := (t7)
  let e6 (u0 : M) : Prop := (t3 (e0 u0) (e5))
  let e7 (u0 : M) : Prop := (t1 (e0 u0))
  let e8 (u0 : M) : Prop := (t1 (e3 u0))
  let e9 (u0 : M) : Prop := (t3 (e3 u0) (e5))
  let e10 (u0 : M) : Prop := (t3 (e4 u0) (e6 u0))
  let e11 (u0 : M) : Prop := (t3 (e6 u0) (e7 u0))
  let e12 (u0 : M) : Prop := (t3 (e4 u0) (e7 u0))
  let e13 (u0 : M) : Prop := (t0 (e11 u0) (e12 u0))
  let e16  : Prop := (t3 ((show Prop from (t17 (M := M) (a0) (e2)))) ((show Prop from (t8 (M := M) (fun x0_0 : M => (e7 x0_0))))))
  have v0 := fun z0 : M => p149 (e4 z0) (e6 z0) (e7 z0)
  have v1 := fun z0 : M => p238 (e0 z0) (e3 z0) (e5)
  have v2 := fun z0 : M => p323 (e3 z0)
  have v3 := fun z0 : M => p2044 (M := M) z0
  have v4 := fun z0 : M => p118 (e8 z0) (e9 z0) (v2 z0) (v3 z0)
  have v5 := fun z0 : M => b3 (e9 z0) (e10 z0) (v1 z0) (v4 z0)
  have v6 := fun z0 : M => b3 (e10 z0) (e13 z0) (v0 z0) (v5 z0)
  have v7 := fun z0 : M => p323 (e0 z0)
  have v8 := fun z0 : M => b3 (e11 z0) (e12 z0) (v6 z0) (v7 z0)
  have v9 := p367 (M := M) (fun w0 : M => (e4 w0)) (fun w0 : M => (e7 w0)) ((fun w0 : M => v8 w0))
  have v10 : (e16) := (show (e16) from v9)
  exact v10
-- Actual MMB 2049 sseq0
theorem p2067 (a0 : (M → Prop))  : (t17 (M := M) (t75 (M := M) (t120 (t28 (M := M))) (a0)) (t120 (t28 (M := M)))) := by
  let e1  : (M → Prop) := (t120 ((show M from (t28 (M := M)))))
  let e2  : (M → Prop) := (t75 (M := M) (e1) (a0))
  let e3 (u0 : M) : M := (t64 (M := M) u0)
  let e4 (u0 : M) : Prop := (t16 (M := M) (e3 u0) (e1))
  let e5 (u0 : M) : Prop := (t16 (M := M) u0 (e2))
  let e6 (u0 : M) : Prop := (t1 (e5 u0))
  have v0 := p2048 (M := M) (e2)
  have v1 := fun z0 : M => p1361 (M := M) (e1) (a0) z0
  have v2 := fun z0 : M => p2044 (M := M) (e3 z0)
  have v3 := fun z0 : M => p48 (e4 z0) (e5 z0) (v1 z0) (v2 z0)
  have v4 := b325 (M := M) (fun w0 : M => (e6 w0)) ((fun w0 : M => v3 w0))
  have v5 := p118 ((show Prop from (t8 (M := M) (fun x0_0 : M => (e6 x0_0))))) ((show Prop from (t17 (M := M) (e2) (e1)))) (v0) (v4)
  exact v5
-- Actual MMB 2068 xp02
theorem p2069 (a0 : (M → Prop))  : (t3 (t17 (M := M) (t76 (M := M) (a0)) (t120 (t28 (M := M)))) (t17 (M := M) (a0) (t120 (t28 (M := M))))) := by
  let e0  : (M → Prop) := (t76 (M := M) (a0))
  let e2  : (M → Prop) := (t120 ((show M from (t28 (M := M)))))
  let e4  : Prop := (t18 (M := M) (e0) (e2))
  let e5  : Prop := (t17 (M := M) (a0) (e2))
  let e10  : (M → Prop) := (t22 (M := M))
  let e11  : (M → Prop) := (t75 (M := M) (e2) (e10))
  let e12  : Prop := (t18 (M := M) (a0) (e11))
  have v0 := p151 ((show Prop from (t17 (M := M) (e0) (e2)))) (e4) (e5)
  have v1 := p2047 (M := M) (e0)
  have v2 := ((v0) (v1))
  have v3 := p149 (e4) (e12) (e5)
  have v4 := p1398 (M := M) (e2) (a0)
  have v5 := ((v3) (v4))
  have v6 := p149 (e12) ((show Prop from (t18 (M := M) (a0) (e2)))) (e5)
  have v7 := p605 (M := M) (a0) (e11) (e2)
  have v8 := p2067 (M := M) (e10)
  have v9 := ((v7) (v8))
  have v10 := ((v6) (v9))
  have v11 := p2047 (M := M) (a0)
  have v12 := ((v10) (v11))
  have v13 := ((v5) (v12))
  have v14 := ((v2) (v13))
  exact v14
-- Actual MMB 2070 rneq0
theorem p2071   : (t17 (M := M) (t76 (M := M) (t120 (t28 (M := M)))) (t120 (t28 (M := M)))) := by
  let e1  : (M → Prop) := (t120 ((show M from (t28 (M := M)))))
  have v0 := p2069 (M := M) (e1)
  have v1 := p554 (M := M) (e1)
  have v2 := p118 ((show Prop from (t17 (M := M) (e1) (e1)))) ((show Prop from (t17 (M := M) ((show (M → Prop) from (t76 (M := M) (e1)))) (e1)))) (v0) (v1)
  exact v2
-- Actual MMB 2072 rn0
theorem p2074   : (t72 (M := M) (t120 (t28 (M := M)))) := by
  let e0 (u0 : M) (u1 : M) : M := (t63 (M := M) u0 u1)
  let e2  : (M → Prop) := (t120 ((show M from (t28 (M := M)))))
  let e3 (u0 : M) (u1 : M) : Prop := (t16 (M := M) (e0 u0 u1) (e2))
  let e4 (u0 : M) (u1 : M) : M := (t63 (M := M) u0 u1)
  let e5 (u0 : M) (u1 : M) : Prop := (t16 (M := M) (e4 u0 u1) (e2))
  let e6 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 u1)
  let e7 (u0 : M) (u1 : M) (u2 : M) : Prop := (t0 (e5 u0 u2) (e6 u1 u2))
  let e8 (u0 : M) (u1 : M) : Prop := (t1 (e3 u0 u1))
  let e9 (u0 : M) (u1 : M) (u2 : M) : Prop := (t0 (e3 u0 u1) (e7 u0 u1 u2))
  let e10 (u0 : M) (u1 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e9 u0 u1 x0_0)))
  let e11 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e10 u0 x0_0)))
  let e12  : Prop := (t72 (M := M) (e2))
  have v0 := fun z0 : M => fun z1 : M => fun z2 : M => p22 (e3 z0 z1) (e7 z0 z1 z2)
  have v1 := fun z0 : M => fun z1 : M => p2044 (M := M) (e0 z0 z1)
  have v2 := fun z0 : M => fun z1 : M => fun z2 : M => b3 (e8 z0 z1) (e9 z0 z1 z2) (v0 z0 z1 z2) (v1 z0 z1)
  have v3 := fun z0 : M => fun z1 : M => b325 (M := M) (fun w0 : M => (e9 z0 z1 w0)) ((fun w0 : M => v2 z0 z1 w0))
  have v4 := fun z0 : M => b325 (M := M) (fun w0 : M => (e10 z0 w0)) ((fun w0 : M => v3 z0 w0))
  have v5 := b325 (M := M) (fun w0 : M => (e11 w0)) ((fun w0 : M => v4 w0))
  have v6 : (e12) := (show (e12) from v5)
  exact v6
-- Actual MMB 2075 rapp01

end ZF209.MM0ModelReplay
end

section
/-! unit: ModelReplay2093 (from ProofSources/ModelReplay2093.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
-- Actual MMB 2087 elobind
theorem p2088 (a0 : M)  : (t3 (t16 (M := M) (a0) (t120 (t30 (M := M)))) (t10 (M := M) (a0) (t28 (M := M)))) := by
  let e0  : M := (t30 (M := M))
  let e1  : (M → Prop) := (t120 (e0))
  let e2  : Prop := (t16 (M := M) (a0) (e1))
  let e4  : M := (t28 (M := M))
  let e5  : Prop := (t10 (M := M) (a0) (e4))
  let e7  : Prop := (t16 (M := M) (e4) (e1))
  have v0 := p921 (M := M) (a0)
  have v1 := p2043 (M := M) (a0) (e0)
  have v2 := p153 (e2) ((show Prop from (t48 (M := M) (a0) (e0)))) (e5) (v0) (v1)
  have v3 := p2025 (M := M) (e0)
  have v4 := p1242 (M := M)
  have v5 := p118 ((show Prop from (t62 (M := M) (e0)))) (e7) (v3) (v4)
  have v6 := p572 (M := M) (e1) (a0) (e4)
  have v7 := p122 (e5) (e7) (e2) (v5) (v6)
  have v8 := p112 (e2) (e5) (v2) (v7)
  exact v8
-- Actual MMB 2089 elpow2
theorem p2089 (a0 : M) (a1 : M)  : (t3 (t16 (M := M) (a0) (t120 (t117 (M := M) (t31 (M := M)) (a1)))) (t10 (M := M) (a0) (a1))) := by
  let e1  : M := (t117 (M := M) ((show M from (t31 (M := M)))) (a1))
  let e4  : M := (t30 (M := M))
  let e5  : M := (t118 (M := M) (e4) (a1))
  let e7  : Prop := (t16 (M := M) (a0) ((show (M → Prop) from (t120 (e5)))))
  let e8  : Prop := (t10 (M := M) (a0) (a1))
  let e14  : Prop := (t47 (M := M) (a1) (a0))
  let e15  : M := (t46 (M := M) (a0) (a1))
  let e17  : Prop := (t16 (M := M) (e15) ((show (M → Prop) from (t120 (e4)))))
  let e18  : Prop := (t2 (e14) (e17))
  let e22  : Prop := (t47 (M := M) (a0) (a1))
  let e23  : Prop := (t2 (e14) (e22))
  have v0 := p151 ((show Prop from (t16 (M := M) (a0) ((show (M → Prop) from (t120 (e1))))))) (e7) (e8)
  have v1 := p2020 (M := M) (a0) (e5) (e1)
  have v2 := p1996 (M := M) (a1)
  have v3 := ((v1) (v2))
  have v4 := ((v0) (v3))
  have v5 := p149 (e7) (e18) (e8)
  have v6 := p2027 (M := M) (a0) (e4) (a1)
  have v7 := ((v5) (v6))
  have v8 := p152 (e18) (e23) (e8)
  have v9 := p152 (e17) ((show Prop from (t10 (M := M) (e15) ((show M from (t28 (M := M))))))) (e22)
  have v10 := p2088 (M := M) (e15)
  have v11 := ((v9) (v10))
  have v12 := p939 (M := M) (a0) (a1)
  have v13 := ((v11) (v12))
  have v14 := p204 (e14) (e17) (e22) (v13)
  have v15 := ((v8) (v14))
  have v16 := p149 (e8) ((show Prop from (t10 (M := M) (a1) (a0)))) (e23)
  have v17 := p345 (M := M) (a0) (a1)
  have v18 := ((v16) (v17))
  have v19 := p876 (M := M) (a1) (a0)
  have v20 := ((v18) (v19))
  have v21 := ((v15) (v20))
  have v22 := ((v7) (v21))
  have v23 := ((v4) (v22))
  exact v23
-- Actual MMB 2090 finns
theorem p2090 (a0 : M)  : (t49 (M := M) (t120 (a0))) := by
  let e0  : (M → Prop) := (t120 (a0))
  let e1 (u0 : M) : Prop := (t48 (M := M) u0 (a0))
  let e2  : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (e1 x0_0)))
  let e3 (u0 : M) : Prop := (t16 (M := M) u0 (e0))
  let e4 (u0 : M) : Prop := (t0 (e3 u0) (e1 u0))
  let e6  : Prop := (t18 (M := M) (e0) (e2))
  let e7  : Prop := (t49 (M := M) (e2))
  let e8  : Prop := (t49 (M := M) (e0))
  have v0 := p972 (M := M) (e0) (e2)
  have v1 := p699 (M := M) (e0) (fun w1 : M => (e1 w1))
  have v2 := fun z0 : M => p2043 (M := M) z0 (a0)
  have v3 := b325 (M := M) (fun w0 : M => (e4 w0)) ((fun w0 : M => v2 w0))
  have v4 := p117 ((show Prop from (t8 (M := M) (fun x0_0 : M => (e4 x0_0))))) (e6) (v1) (v3)
  have v5 := b3 (e6) ((show Prop from (t0 (e7) (e8)))) (v0) (v4)
  have v6 := p973 (M := M) (a0)
  have v7 := b3 (e7) (e8) (v5) (v6)
  exact v7
-- Actual MMB 2091 lowereqd
theorem p2091 (a0 : Prop) (a1 : (M → Prop)) (a2 : (M → Prop)) (h0 : (t0 (a0) (t17 (M := M) (a1) (a2)))) : (t0 (a0) (t10 (M := M) (t121 (a1)) (t121 (a2)))) := by
  let e0 (u0 : M) : (M → Prop) := (t120 u0)
  let e1 (u0 : M) : Prop := (t17 (M := M) (e0 u0) (a1))
  let e2 (u0 : M) : Prop := (t17 (M := M) (e0 u0) (a2))
  let e8  : Prop := (t0 (a0) ((show Prop from (t10 (M := M) ((show M from (t121 (a1)))) ((show M from (t121 (a2))))))))
  have v0 := fun z0 : M => p581 (M := M) (a0) (e0 z0) (a1) (a2) (h0)
  have v1 := p584 (M := M) (a0) (fun w1 : M => (e1 w1)) (fun w1 : M => (e2 w1)) ((fun w1 : M => v0 w1))
  have v2 := p748 (M := M) (a0) ((show (M → Prop) from (t15 (M := M) (fun x0_0 : M => (e1 x0_0))))) ((show (M → Prop) from (t15 (M := M) (fun x0_0 : M => (e2 x0_0))))) (v1)
  have v3 : (e8) := (show (e8) from v2)
  exact v3
-- Actual MMB 2092 lowereq
theorem p2092 (a0 : (M → Prop)) (a1 : (M → Prop))  : (t0 (t17 (M := M) (a0) (a1)) (t10 (M := M) (t121 (a0)) (t121 (a1)))) := by
  let e0  : Prop := (t17 (M := M) (a0) (a1))
  have v0 := p8 (e0)
  have v1 := p2091 (M := M) (e0) (a0) (a1) (v0)
  exact v1
-- Actual MMB 2093 nflower

end ZF209.MM0ModelReplay
end

section
/-! unit: ModelLowerInductionCertificate (from ProofSources/ModelLowerInductionCertificate.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
open ZF209.MM0ModelPeano
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
def lowerInductionFormula (φ : ArithmeticSemiformula Nat 1) : ArithmeticSemiformula Nat 1 :=
 (@HArrow.hArrow _ _ _ Arrow.instHArrow (∃¹ (∀¹ ((literalBitMembershipFormula ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> (![])))) 🡘 (φ ⇜ ((Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 0), (Semiterm.bvar 2)]) :> (![])))))) (∃¹ (∀¹ ((φ ⇜ ((Semiterm.bvar 0) :> (![]))) 🡘 (literalBitMembershipFormula ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> (![]))))))))
lemma lowerInductionFormula_eval (φ : ArithmeticSemiformula Nat 1) (e : Nat → M) (n : M) :
 (lowerInductionFormula φ).Eval ![n] e ↔
 ((∃s,∀k,t120 s k ↔ φ.Eval ![k+n] e) → ∃s,∀k,φ.Eval ![k] e ↔ t120 s k) := by
 simp [lowerInductionFormula,Semiformula.eval_rew,Function.comp_def,Matrix.comp_vecCons',Matrix.empty_eq]
 have hv (x:M) : (fun _ : Fin 1=>x)=![x] := by
   funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 simp only [hv,literalBitMembershipFormula_eval]
 simp

noncomputable def lowerInduction_certificate {e : Nat → M} {P : M → Prop}
 (p : FormulaCertificate e 1 (fun v => P (v 0))) :
 FormulaCertificate e 1 (fun v =>
 (∃s,∀k,t120 s k ↔ P (k+v 0)) → ∃s,∀k,P k ↔ t120 s k) where
 formula := lowerInductionFormula p.formula
 correct := by
   intro v
   have hv : ![v 0]=v := by funext i; exact Fin.cases rfl (fun j=>Fin.elim0 j) i
   rw [←hv,lowerInductionFormula_eval]
   simp only [←p.correct]
   rfl
end ZF209.MM0ModelReplay
end


